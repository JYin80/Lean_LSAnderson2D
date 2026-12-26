module

public import AndersonEdge.Glue.Cells
public import AndersonEdge.Glue.Copies

/-!
# The polynomial bounds before the patching

§25.3 [sub:common-path-3]: inverse variance, squared diffusion length, ranges and absolute rows of
the host and of the primary matrices are at most `Z = u^{4B+200}`, and the side of a tile is above
`Z^{50}u⁵`. The row sums of the comparison contain the diagonal, which is bounded through the root.
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Stage Anderson2D.Assign

noncomputable section

namespace AndersonEdge

/-- The rows of a block diagonal matrix: with at most `ℓ²` sites in a cell and norm at most `t`, the
absolute row sums are at most `ℓt`, §25.3 [sub:common-path-3]. -/
theorem block_row {l : ℕ} [NeZero l] {κc : Type*} [DecidableEq κc] (cell : Site l → κc) {ℓ t : ℝ}
    (hℓ : 0 ≤ ℓ) (ht : 0 ≤ t)
    (hc : ∀ x, ((Finset.univ.filter fun z => cell z = cell x).card : ℝ) ≤ ℓ ^ 2)
    {R : Matrix (Site l) (Site l) ℂ} (hR : ∀ x z, cell x ≠ cell z → R x z = 0)
    (hn : OpNormLe R t) (x : Site l) : ∑ z, ‖R x z‖ ≤ ℓ * t := by
  classical
  have hs0 : 0 ≤ ∑ z, ‖R x z‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : ∑ z, ‖R x z‖ ^ 2 ≤ t ^ 2 := by
    have e : (R *ᵥ fun z => starRingEnd ℂ (R x z)) x = ((∑ z, ‖R x z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Complex.mul_conj', Complex.ofReal_pow]
    have h1 := (Finset.single_le_sum
      (f := fun a => ‖(R *ᵥ fun z => starRingEnd ℂ (R x z)) a‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ x)).trans (hn fun z => starRingEnd ℂ (R x z))
    simp only [Complex.norm_conj] at h1
    rw [e, Complex.norm_of_nonneg hs0] at h1
    by_contra h
    push Not at h
    have h2 : 0 < ∑ z, ‖R x z‖ ^ 2 := lt_of_le_of_lt (sq_nonneg t) h
    nlinarith [mul_pos h2 (sub_pos.2 h)]
  have hsum : ∑ z, ‖R x z‖ = ∑ z ∈ Finset.univ.filter (fun z => cell z = cell x), ‖R x z‖ := by
    symm
    refine Finset.sum_filter_of_ne fun z _ hz => ?_
    by_contra h
    exact hz (by rw [hR x z (Ne.symm h), norm_zero])
  rw [hsum]
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ.filter fun z => cell z = cell x)
    (fun z => ‖R x z‖) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h1
  refine (pow_le_pow_iff_left₀ (Finset.sum_nonneg fun _ _ => norm_nonneg _) (mul_nonneg hℓ ht)
    two_ne_zero).1 (h1.trans ?_)
  rw [mul_pow, mul_comm (ℓ ^ 2)]
  exact mul_le_mul ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun _ _ _ => sq_nonneg _).trans hs) (hc x) (Nat.cast_nonneg _) (sq_nonneg _)

/-- The diagonal of a real symmetric matrix with a positive root, from its rows off the diagonal:
the row of the pencil times the column of the inverse is `1`, `|G_xx| ≥ 1/2`, and `|G_zx| ≤
2β^{−1/2}` by Ward's identity. -/
theorem root_diag {l : ℕ} [NeZero l] {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {β S : ℝ}
    (hβ : 0 < β) {ν : Site l → ℂ} (hν : IsPositiveRoot H 0 β ν)
    (hy : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2) (hS : ∀ x, ∑ z ∈ Finset.univ.erase x, ‖H x z‖ ≤ S)
    (x : Site l) : ‖H x x‖ ≤ β * ‖ν x‖ + 2 * (1 + 2 * S / Real.sqrt β) := by
  classical
  obtain ⟨hdet, hdiag, -⟩ := hν
  obtain ⟨P, hP⟩ : ∃ P, P = fieldPencil H 0 β ν := ⟨_, rfl⟩
  rw [← hP] at hdet hdiag
  obtain ⟨G, hG⟩ : ∃ G, G = P⁻¹ := ⟨_, rfl⟩
  have hPG : P * G = 1 := hG ▸ mul_nonsing_inv _ hdet
  have hGP : G * P = 1 := hG ▸ nonsing_inv_mul _ hdet
  have hPe : P = H - (β : ℂ) • diagonal ν := by simp [hP, fieldPencil]
  have hHt : Hᵀ = H := by
    ext a b
    have h1 : star (H a b) = H b a := hH.1.apply b a
    have h2 : star (H a b) = H a b := Complex.conj_eq_iff_im.2 (hH.2 a b)
    rw [transpose_apply, ← h1, h2]
  have hGt : Gᵀ = G := by
    have h1 : Pᵀ = P := by
      rw [hPe, transpose_sub, transpose_smul, diagonal_transpose, hHt]
    rw [hG, transpose_nonsing_inv, h1]
  have hdiff : Pᴴ - P = diagonal fun z => (β : ℂ) * (ν z - starRingEnd ℂ (ν z)) := by
    have h1 : Pᴴ = H - (β : ℂ) • diagonal (star ν) := by
      rw [hPe, conjTranspose_sub, conjTranspose_smul, diagonal_conjTranspose, hH.1.eq]
      simp
    rw [h1, hPe]
    ext a b
    by_cases h : a = b
    · subst h
      simp
      ring
    · simp [h]
  have hGG : G - Gᴴ = G * (Pᴴ - P) * Gᴴ := by
    have h1 : Pᴴ * Gᴴ = 1 := by rw [← conjTranspose_mul, hGP, conjTranspose_one]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, h1, Matrix.mul_one, hGP, Matrix.one_mul]
  have hGx : G x x = ν x := by rw [hG, ← hdiag x]
  have hward : β * ∑ z, (ν z).im * ‖G x z‖ ^ 2 = (ν x).im := by
    have e := congrFun (congrFun hGG x) x
    rw [hdiff, Matrix.sub_apply, conjTranspose_apply, Matrix.mul_apply] at e
    have t : ∀ z, (G * diagonal fun z => (β : ℂ) * (ν z - starRingEnd ℂ (ν z))) x z * Gᴴ z x =
        ((β * (2 * (ν z).im) * ‖G x z‖ ^ 2 : ℝ) : ℂ) * Complex.I := fun z => by
      have h1 : G x z * starRingEnd ℂ (G x z) = (‖G x z‖ : ℂ) ^ 2 := Complex.mul_conj' _
      have h2 := Complex.sub_conj (ν z)
      rw [mul_diagonal, conjTranspose_apply, h2, ← starRingEnd_apply]
      push_cast
      rw [← h1]
      ring
    rw [Finset.sum_congr rfl fun z _ => t z, ← Finset.sum_mul, ← Complex.ofReal_sum,
      ← starRingEnd_apply, Complex.sub_conj, hGx] at e
    have e' := congrArg Complex.im e
    simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one] at e'
    have e2 : ∑ z, β * (2 * (ν z).im) * ‖G x z‖ ^ 2 =
        2 * (β * ∑ z, (ν z).im * ‖G x z‖ ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e2] at e'
    linarith
  have hsq : ∑ z, ‖G x z‖ ^ 2 ≤ 4 / β := by
    have h1 : ∑ z, (1 / 2 : ℝ) * ‖G x z‖ ^ 2 ≤ ∑ z, (ν z).im * ‖G x z‖ ^ 2 :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (hy z).1 (sq_nonneg _)
    rw [← Finset.mul_sum] at h1
    rw [le_div_iff₀ hβ]
    have h2 := mul_le_mul_of_nonneg_left h1 hβ.le
    rw [hward] at h2
    nlinarith [(hy x).2]
  have hsqrt : 0 < Real.sqrt β := Real.sqrt_pos.2 hβ
  have hcol : ∀ z, ‖G z x‖ ≤ 2 / Real.sqrt β := fun z => by
    have e : G z x = G x z := by
      have := congrFun (congrFun hGt x) z
      rwa [transpose_apply] at this
    rw [e]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [div_pow, Real.sq_sqrt hβ.le, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact (Finset.single_le_sum (f := fun z => ‖G x z‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ z)).trans hsq
  have hS0 : 0 ≤ S := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hS x)
  have hrow : P x x * ν x = 1 - ∑ z ∈ Finset.univ.erase x, H x z * G z x := by
    have e := congrFun (congrFun hPG x) x
    rw [Matrix.mul_apply, Matrix.one_apply_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      hGx] at e
    have e2 : ∑ z ∈ Finset.univ.erase x, P x z * G z x =
        ∑ z ∈ Finset.univ.erase x, H x z * G z x := Finset.sum_congr rfl fun z hz => by
      have h : x ≠ z := (Finset.ne_of_mem_erase hz).symm
      simp [hPe, h]
    rw [e2] at e
    linear_combination e
  have hnorm : ‖P x x‖ * ‖ν x‖ ≤ 1 + S * (2 / Real.sqrt β) := by
    rw [← norm_mul, hrow]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [norm_one]) ?_)
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∑ z ∈ Finset.univ.erase x, ‖H x z * G z x‖ ≤
        ∑ z ∈ Finset.univ.erase x, ‖H x z‖ * (2 / Real.sqrt β) := Finset.sum_le_sum fun z _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hcol z) (norm_nonneg _)
    rw [← Finset.sum_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (hS x) (by positivity))
  have hν2 : 1 / 2 ≤ ‖ν x‖ :=
    (hy x).1.trans ((le_abs_self _).trans (Complex.abs_im_le_norm _))
  have hPx : ‖P x x‖ ≤ 2 * (1 + 2 * S / Real.sqrt β) := by
    have h1 := (mul_le_mul_of_nonneg_left hν2 (norm_nonneg (P x x))).trans hnorm
    have e : 2 * (1 + 2 * S / Real.sqrt β) = 2 * (1 + S * (2 / Real.sqrt β)) := by ring
    linarith
  have e : H x x = P x x + (β : ℂ) * ν x := by simp [hPe]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_of_nonneg hβ.le]
  linarith

/-! ### The scales -/

/-- `M₁^{100} = Z = u^{4B+200}`, §25.3 [sub:common-path-3]. -/
private lemma zbound_pow {u B : ℝ} (hu : 0 ≤ u) : glueM u B ^ 100 = u ^ (4 * B + 200) := by
  rw [glueM, ← Real.rpow_mul_natCast hu]
  norm_num
  ring_nf

/-- A constant at most `u` costs one power of `u`. -/
private lemma zbound_absorb {u c a b : ℝ} (hu : 1 ≤ u) (hc : c ≤ u) (hab : a + 1 ≤ b) :
    c * u ^ a ≤ u ^ b := by
  have hu0 : 0 < u := by linarith
  refine (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hu0.le _)).trans ?_
  have e : u * u ^ a = u ^ (a + 1) := by rw [Real.rpow_add_one hu0.ne', mul_comm]
  rw [e]
  exact Real.rpow_le_rpow_of_exponent_le hu hab

/-- The variances of all joins on a mesh `h ≥ u^{−2B}/2`, §25.3 [sub:common-path-3]. -/
private lemma zbound_scale (L₀ : ℝ) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (u γ h B : ℝ) (n : ℕ) (F : Fr n), u₀ ≤ u → GlueFrame u γ L₀ F → 0 < h → h ^ 2 = u * γ →
    u ^ (-(2 * B)) / 2 ≤ h → (F.N : ℝ) + 1 ≤ 61 * Real.log u + 2 ∧
      ∀ j ≤ F.N, 0 < F.bet j ∧ F.bet j ≤ F.m.im ^ 2 * γ ∧
        (F.bet j)⁻¹ ≤ 256 * u ^ (4 * B + 61) := by
  obtain ⟨u₀, h1, H⟩ := frame_ok L₀ hL
  refine ⟨u₀, h1, fun u γ h B n F hu hF hh hsq hmesh => ?_⟩
  have hu1 : 1 ≤ u := h1.trans hu
  have hu0 : 0 < u := by linarith
  obtain ⟨-, hN, hj⟩ := H u γ n F hu hF
  refine ⟨hN, fun j hjN => ?_⟩
  obtain ⟨-, -, hb0, hb1, hb2⟩ := hj j hjN
  refine ⟨hb0, hb1, ?_⟩
  obtain ⟨hγ, -, -⟩ := hF.var
  obtain ⟨hY1, -⟩ := hF.root
  have hγlow : u ^ (-(4 * B + 1)) / 4 ≤ γ := by
    have h2 := pow_le_pow_left₀ (div_nonneg (Real.rpow_nonneg hu0.le _) two_pos.le) hmesh 2
    rw [hsq, div_pow, ← Real.rpow_mul_natCast hu0.le] at h2
    have e : u ^ (-(2 * B) * ((2 : ℕ) : ℝ)) = u ^ (-(4 * B + 1)) * u := by
      rw [← Real.rpow_add_one hu0.ne']
      push_cast
      ring_nf
    rw [e] at h2
    have h3 : u * (u ^ (-(4 * B + 1)) / 4) ≤ u * γ := le_trans (le_of_eq (by ring)) h2
    exact le_of_mul_le_mul_left h3 hu0
  have hlow : u ^ (-(4 * B + 61)) / 256 ≤ F.bet j := by
    refine le_trans ?_ hb2
    have e : u ^ (-(4 * B + 61)) = u ^ (-(4 * B + 1)) * u ^ (-(60 : ℝ)) := by
      rw [← Real.rpow_add hu0]
      ring_nf
    have hY : (1 / 64 : ℝ) ≤ F.m.im ^ 2 := by nlinarith
    have h4 : (1 / 64 : ℝ) * (u ^ (-(4 * B + 1)) / 4) ≤ F.m.im ^ 2 * γ :=
      mul_le_mul hY hγlow (div_nonneg (Real.rpow_nonneg hu0.le _) (by norm_num)) (sq_nonneg _)
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h4 (Real.rpow_nonneg hu0.le _))
    rw [e]
    ring
  refine (inv_anti₀ (div_pos (Real.rpow_pos_of_pos hu0 _) (by norm_num)) hlow).trans
    (le_of_eq ?_)
  rw [inv_div, Real.rpow_neg hu0.le, div_inv_eq_mul]

/-- The scales at `s_w` on a mesh `h ≥ u^{−2B}/2`, §25.3 [sub:common-path-3]: `β_w^{−1}` and `ℓ_w²`
are at most `Z`. -/
theorem scale_z (B L₀ : ℝ) (hB : 0 < B) (hL : 1 ≤ L₀) : ∃ u₀ : ℝ, 1 ≤ u₀ ∧
    ∀ (u γ h : ℝ) (n : ℕ) (F : Fr n), u₀ ≤ u → GlueFrame u γ L₀ F → 0 < h → h ^ 2 = u * γ →
    u ^ (-(2 * B)) / 2 ≤ h →
      0 < F.bet F.N ∧ (F.bet F.N)⁻¹ ≤ glueM u B ^ 100 ∧ 1 ≤ u / F.m.im / F.bet F.N ∧
        u / F.m.im / F.bet F.N ≤ glueM u B ^ 100 := by
  have _ := hB
  obtain ⟨u₁, -, H⟩ := zbound_scale L₀ hL
  refine ⟨max u₁ 2048, le_trans (by norm_num) (le_max_right _ _), ?_⟩
  intro u γ h n F hu hF hh hsq hmesh
  have h2048 : (2048 : ℝ) ≤ u := (le_max_right _ _).trans hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hb0, hb1, hbi⟩ :=
    (H u γ h B n F ((le_max_left _ _).trans hu) hF hh hsq hmesh).2 F.N le_rfl
  obtain ⟨hγ, hγ1, -⟩ := hF.var
  obtain ⟨hY1, hY2⟩ := hF.root
  have hY0 : 0 < F.m.im := by linarith
  have hb4 : F.bet F.N ≤ 1 / 4 := by
    have hY : F.m.im ^ 2 ≤ 1 / 4 := by nlinarith
    exact hb1.trans ((mul_le_mul hY hγ1 hγ.le (by norm_num)).trans (by norm_num))
  rw [zbound_pow hu0.le]
  refine ⟨hb0, hbi.trans (zbound_absorb hu1 (by linarith) (by linarith)), ?_, ?_⟩
  · rw [one_le_div hb0, le_div_iff₀ hY0]
    have h3 : F.bet F.N * F.m.im ≤ 1 / 4 * (1 / 2) := mul_le_mul hb4 hY2 hY0.le (by norm_num)
    linarith
  · have h3 : u / F.m.im ≤ 8 * u := by
      rw [div_le_iff₀ hY0]
      nlinarith
    rw [div_eq_mul_inv]
    refine (mul_le_mul h3 hbi (inv_nonneg.2 hb0.le) (by linarith)).trans ?_
    have e : 8 * u * (256 * u ^ (4 * B + 61)) = 2048 * u ^ (4 * B + 61 + 1) := by
      rw [Real.rpow_add_one hu0.ne' (4 * B + 61)]
      ring
    rw [e]
    exact zbound_absorb hu1 h2048 (by linarith)

/-! ### The matrix after the last join -/

/-- A function of a real matrix is symmetric. -/
private lemma zbound_cfc_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ℝ → ℝ)
    (M : Matrix ι ι ℝ) : (cfc f M)ᵀ = cfc f M := by
  have h : IsSelfAdjoint (cfc f M) := cfc_predicate f M
  rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
  exact h.star_eq

/-- The installed correction of a join, a sum over its cells of symmetrized blocks, is symmetric. -/
private lemma zbound_corr_symm {l : ℕ} [NeZero l] {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ)
    (ω : Ω) (x z : Site l) : stageCorrE' c j ω x z = stageCorrE' c j ω z x := by
  classical
  unfold stageCorrE'
  rw [Matrix.sum_apply, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hΨ : ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ))ᵀ =
      (1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ) := by
    rw [transpose_smul, transpose_add, transpose_transpose, add_comm]
  have h : (Anderson2D.CommonJump.install (cellBlock (c.cell j) i (c.V j ω i))
      ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ)))ᵀ =
      Anderson2D.CommonJump.install (cellBlock (c.cell j) i (c.V j ω i))
        ((1 / 2 : ℝ) • (c.Φ j ω i + (c.Φ j ω i)ᵀ)) := by
    unfold Anderson2D.CommonJump.install
    rw [transpose_mul, transpose_mul, zbound_cfc_symm, hΨ, Matrix.mul_assoc]
  have := congrFun (congrFun h z) x
  rwa [transpose_apply] at this

/-- A function of a real matrix commutes with what the matrix commutes with. -/
private lemma zbound_cfc_commute {ι : Type*} [Fintype ι] [DecidableEq ι] {M D : Matrix ι ι ℝ}
    (h : Commute M D) (f : ℝ → ℝ) : Commute (cfc f M) D := by
  by_cases hM : IsSelfAdjoint M
  · have hfin : (spectrum ℝ M).Finite := Matrix.finite_real_spectrum (A := M)
    obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ t ∈ spectrum ℝ M, p.eval t = f t :=
      ⟨Lagrange.interpolate hfin.toFinset id f, fun t ht =>
        Lagrange.eval_interpolate_at_node (s := hfin.toFinset) (v := id) f
          (Set.injOn_id _) (hfin.mem_toFinset.2 ht)⟩
    have e : cfc f M = Polynomial.aeval M p := by
      rw [← cfc_polynomial p M hM]
      exact cfc_congr fun t ht => (hp t ht).symm
    rw [e]
    exact (Algebra.commute_of_mem_adjoin_singleton_of_commute
      (Polynomial.aeval_mem_adjoin_singleton ℝ M) h.symm).symm
  · rw [cfc_apply_of_not_predicate M hM]
    exact Commute.zero_left D

/-- The installation of a block on a cell, in the metric of that cell, is supported on the cell. -/
private lemma zbound_install_supp {l : ℕ} [NeZero l] {κ : Type*} (cell : Site l → κ) (i : κ)
    (X Ψ : Matrix (Site l) (Site l) ℝ) (hΨ : ∀ s t, Ψ s t ≠ 0 → cell s = i ∧ cell t = i)
    {y y' : Site l} (h : Anderson2D.CommonJump.install (cellBlock cell i X) Ψ y y' ≠ 0) :
    cell y = i ∧ cell y' = i := by
  classical
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Site l) (Site l) ℝ,
      D = diagonal fun s => if cell s = i then 1 else 0 := ⟨_, rfl⟩
  have hDΨ : D * Ψ * D = Ψ := by
    ext s t
    rw [hD, mul_diagonal, diagonal_mul]
    by_cases h0 : Ψ s t = 0
    · simp [h0]
    · obtain ⟨hs, ht⟩ := hΨ s t h0
      simp [hs, ht]
  have hcomm : Commute (cellBlock cell i X) D := by
    ext s t
    rw [hD, mul_diagonal, diagonal_mul]
    simp only [cellBlock, of_apply]
    by_cases hs : cell s = i <;> by_cases ht : cell t = i <;> simp [hs, ht]
  obtain ⟨W, hW⟩ : ∃ W, W = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (cellBlock cell i X) := ⟨_, rfl⟩
  have hWD : W * D = D * W := hW ▸ (zbound_cfc_commute hcomm _).eq
  have e : W * Ψ * W = D * (W * Ψ * W) * D := by
    calc W * Ψ * W = W * (D * Ψ * D) * W := by rw [hDΨ]
      _ = (W * D) * Ψ * (D * W) := by simp only [Matrix.mul_assoc]
      _ = (D * W) * Ψ * (W * D) := by rw [hWD]
      _ = D * (W * Ψ * W) * D := by simp only [Matrix.mul_assoc]
  unfold Anderson2D.CommonJump.install at h
  rw [← hW, e, hD, mul_diagonal, diagonal_mul] at h
  constructor
  · by_contra hy
    simp [hy] at h
  · by_contra hy
    simp [hy] at h

/-- The absolute row sums of the hopping matrix are at most `4`. -/
private lemma zbound_hop {l : ℕ} [NeZero l] (x : Site l) : ∑ z, ‖Anderson2D.hopping l x z‖ ≤ 4 := by
  classical
  have h : ∀ a : Site l, ∑ z, ‖(if z = a then (1 : ℂ) else 0)‖ = 1 := fun a => by
    simp [apply_ite (fun w : ℂ => ‖w‖)]
  have h1 : ∀ z, ‖Anderson2D.hopping l x z‖ ≤ ‖(if z = x + (1, 0) then (1 : ℂ) else 0)‖ +
      ‖(if z = x - (1, 0) then (1 : ℂ) else 0)‖ + ‖(if z = x + (0, 1) then (1 : ℂ) else 0)‖ +
      ‖(if z = x - (0, 1) then (1 : ℂ) else 0)‖ := fun z => by
    simp only [Anderson2D.hopping, of_apply]
    exact norm_add_le_of_le norm_add₃_le le_rfl
  refine (Finset.sum_le_sum fun z _ => h1 z).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, h, h, h, h]
  norm_num

/-- The matrix after the last join off the diagonal, at the scale `Y = Im m`. -/
private lemma zbound_off {l n : ℕ} [NeZero l] {Ω κ : Type} {F : Fr n} (hY : F.m.im ≠ 0)
    (c : StageCorr' l Ω κ) (ω : Ω) (G : Fin n → Site l → ℝ) {x z : Site l} (h : x ≠ z) :
    refMat F.m.im F c ω G x z = (F.m.im : ℂ) * Anderson2D.hopping l x z +
      ((∑ j ∈ Finset.range (F.N + 1), stageCorrE' c j ω x z : ℝ) : ℂ) := by
  have hY' : (F.m.im : ℂ) ≠ 0 := by exact_mod_cast hY
  rw [host_ref_apply]
  simp only [h, ite_false, mul_zero, add_zero, sub_zero]
  rw [mul_add, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ hY', one_mul]

/-- The matrix after the last join is real symmetric. -/
private lemma zbound_realSym {l n : ℕ} [NeZero l] {Ω κ : Type} (Yo : ℝ) (F : Fr n)
    (c : StageCorr' l Ω κ) (ω : Ω) (G : Fin n → Site l → ℝ) : RealSym (refMat Yo F c ω G) := by
  have him : ∀ x z : Site l, (Anderson2D.hopping l x z).im = 0 := fun x z => by
    simp [Anderson2D.hopping, apply_ite Complex.im]
  have hre : ∀ x z, (refMat Yo F c ω G x z).im = 0 := fun x z => by
    rw [host_ref_apply]
    simp [him, apply_ite Complex.im]
  have hsym : ∀ x z, refMat Yo F c ω G x z = refMat Yo F c ω G z x := fun x z => by
    by_cases h : x = z
    · rw [h]
    have h1 : Anderson2D.hopping l x z = Anderson2D.hopping l z x := by
      have := congrFun (congrFun (hopping_transpose_eq (l := l)) z) x
      rwa [transpose_apply] at this
    rw [host_ref_apply, host_ref_apply, h1,
      Finset.sum_congr rfl fun j _ => zbound_corr_symm c j ω x z]
    simp only [h, Ne.symm h, ite_false]
  refine ⟨?_, hre⟩
  ext x z
  rw [conjTranspose_apply, ← starRingEnd_apply, Complex.conj_eq_iff_im.2 (hre z x)]
  exact hsym z x

/-- The norm of a real symmetric matrix also bounds it on complex vectors. -/
private lemma zbound_opNorm {l : ℕ} [NeZero l] {R : Matrix (Site l) (Site l) ℝ} {t : ℝ}
    (h : SymOpLe R t) : OpNormLe (R.map Complex.ofReal) t := by
  intro v
  have hr : ∀ a, (((R.map Complex.ofReal) *ᵥ v) a).re = (R *ᵥ fun z => (v z).re) a := fun a => by
    simp [mulVec, dotProduct, Complex.re_sum]
  have hi : ∀ a, (((R.map Complex.ofReal) *ᵥ v) a).im = (R *ᵥ fun z => (v z).im) a := fun a => by
    simp [mulVec, dotProduct, Complex.im_sum]
  have e : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  simp only [e, hr, hi, Finset.sum_add_distrib, mul_add]
  exact add_le_add (h.2 _) (h.2 _)

/-! ### The primary matrices -/

/-- The cost of a cell is at most the cost of its tile. -/
private lemma zbound_cost {L k : ℕ} [NeZero L] {κ : Type} {c : Site L → κ} (v : Site L → ℝ)
    {a : Tl k} {x : Site L} (hx : InTile L k a x)
    (hc : ∀ x z, c x = c z → ∀ a, InTile L k a x → InTile L k a z) :
    ∑ z, cut c (c x) v z ^ 2 ≤ tcost L k v a := by
  classical
  unfold tcost
  rw [Finset.sum_filter]
  refine Finset.sum_le_sum fun z _ => ?_
  unfold cut
  by_cases h1 : c z = c x
  · rw [ite_eq_left h1, ite_eq_left (hc x z h1.symm a hx)]
  · rw [ite_eq_right h1]
    split_ifs
    · nlinarith [sq_nonneg (v z)]
    · simp

/-- The matrices of the primary squares have range and absolute rows at most `Z`, §25.3
[sub:common-path-3] and §32.3 [sub:admission-4]: off the diagonal a square contains the hopping and
the signed blocks of the unmarked tiles only, and the diagonal is bounded through the root. The
exponent does not depend on the power `b₀` of the side of a tile. -/
theorem prim_z (B L₀ CP C₁ Cc : ℝ) (m₀ : ℕ) (hB : 0 < B) (hL : 1 ≤ L₀) (hCP : 0 < CP)
    (hC₁ : 0 < C₁) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∀ (u γ h : ℝ), u₀ ≤ u → 0 < h → h ^ 2 = u * γ → u ^ (-(2 * B)) / 2 ≤ h →
    ∀ (n L k np : ℕ) [NeZero L] [NeZero np] (Ωs : Fin (n + 1) → Type) [∀ i, MeasurableSpace (Ωs i)]
      (σ : Type) [Fintype σ] (F : Fr n), 1 ≤ Fintype.card σ → Fintype.card σ ≤ m₀ → 4 ≤ k →
    2 * k ≤ L → np = 6 * Host.tileLen L k → GlueFrame u γ L₀ F → 0 ≤ F.E → F.E ≤ 4 →
    ∀ (cg : ℕ → Spatial.CellGrid L) (cH : ℕ → Site L → Site L ⊕ Site np)
      (cP : ℕ → Tl k → Site np → Site L ⊕ Site np),
    GlueCells L k np Cc F.N (fun j => Real.sqrt (u / (F.bet j * F.m.im))) cg cH cP →
    ∀ (A : Asg L k np n (GridSpace (Site L) n Ωs) (Site L ⊕ Site np) Empty) (mk : Finset (Tl k))
      (hs : Tl k → σ → Hist np n (Site L ⊕ Site np)) (ω : GridSpace (Site L) n Ωs),
    MaskRule F A mk hs ω → (∀ j, A.c.cell j = cH j) → StatesOk u γ u CP C₁ F hs →
    (∀ j ≤ F.N, ∀ a ∉ mk, tcost L k (A.dv F natD ω j) a ≤ u ^ (1.9 : ℝ)) →
    ∀ (a : Tl k) (ν : Site np → ℂ), IsPositiveRoot (A.prim F.m.im F ω a) 0 (F.bet F.N) ν →
    (∀ x, ‖ν x - F.m / (F.m.im : ℂ)‖ ≤ 1 / 16) → ‖F.m‖ ≤ u →
      RealSym (A.prim F.m.im F ω a) ∧ Host.RangeLe (A.prim F.m.im F ω a) (glueM u B ^ 100) ∧
        Host.RowSumLe (A.prim F.m.im F ω a) (glueM u B ^ 100) := by
  obtain ⟨u₁, -, Hsc⟩ := zbound_scale L₀ hL
  obtain ⟨u₂, -, Hres⟩ := cell_residual CP C₁ L₀ m₀ hCP hC₁ hL
  refine ⟨max (max u₁ u₂) (max 2048 |Cc|),
    le_trans (by norm_num) ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro u γ h hu hh hsq hmesh n L k np _ _ Ωs _ σ _ F hσ1 hσm hk hkL hnp hF _ _ cg cH cP hc
    A mk hs ω hMR hcA hSO hcost a ν hroot hnear hm
  classical
  have hu1' : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu2' : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have h2048 : (2048 : ℝ) ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hCc : |Cc| ≤ u := (le_max_right _ _).trans ((le_max_right _ _).trans hu)
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  obtain ⟨hN, hsc⟩ := Hsc u γ h B n F hu1' hF hh hsq hmesh
  obtain ⟨hγ, hγ1, -⟩ := hF.var
  obtain ⟨hY1, hY2⟩ := hF.root
  have hY0 : 0 < F.m.im := by linarith
  have hb4 : ∀ j ≤ F.N, F.bet j ≤ 1 / 4 := fun j hj => by
    have hY : F.m.im ^ 2 ≤ 1 / 4 := by nlinarith
    exact (hsc j hj).2.1.trans ((mul_le_mul hY hγ1 hγ.le (by norm_num)).trans (by norm_num))
  have hW := hMR.sum.win
  -- the residual of a cell of an unmarked tile
  have hres := fun (j : ℕ) (hj : j ≤ F.N) (b : Tl k) (hb : b ∉ mk) (w : Site L)
      (hw : InTile L k b w) =>
    Hres u γ hu2' n L k np Ωs (Site L ⊕ Site np) σ F hσ1 hσm hk hkL hnp hF A mk hs ω hMR hSO j hj
      b hb w hw
  -- off the diagonal the correction of the host is minus the residual of the cell of the row
  have hhost : ∀ j ≤ F.N, ∀ x x' : Site L, x ≠ x' →
      stageCorrE' A.c j ω x x' = -(A.res F natD ω j (A.c.cell j x)) x x' := by
    intro j hj x x' hxx'
    have term : ∀ w : Site L, Anderson2D.CommonJump.install
        (cellBlock (A.c.cell j) (A.c.cell j w) (A.c.V j ω (A.c.cell j w)))
        ((1 / 2 : ℝ) • (A.c.Φ j ω (A.c.cell j w) + (A.c.Φ j ω (A.c.cell j w))ᵀ)) x x' =
          -(A.res F natD ω j (A.c.cell j w)) x x' := fun w => by
      have h2 : (1 / 2 : ℝ) • (A.c.Φ j ω (A.c.cell j w) + A.c.Φ j ω (A.c.cell j w)) =
          A.c.Φ j ω (A.c.cell j w) := by
        rw [← two_smul ℝ (A.c.Φ j ω (A.c.cell j w)), smul_smul]
        norm_num
      rw [(hMR.symm j w).eq, h2]
      unfold Asg.res
      simp [hxx']
    unfold stageCorrE'
    rw [Matrix.sum_apply]
    rw [← term x]
    refine Finset.sum_eq_single (A.c.cell j x) (fun q hq hne => ?_) fun h => ?_
    swap
    · simp at h
    obtain ⟨w, rfl⟩ : ∃ w, A.c.cell j w = q := by simpa using hq
    rw [term w, neg_eq_zero]
    obtain ⟨b, hb, -⟩ := window_near hk hkL hnp w
    by_cases hbm : b ∈ mk
    · exact hMR.marked j hj b hbm w hb hxx'
    · by_contra hr
      exact hne ((hres j hj b hbm w hb).2.1 x x' hr).1.symm
  -- its absolute rows
  have hhostrow : ∀ j ≤ F.N, ∀ x : Site L,
      ∑ x' ∈ Finset.univ.erase x, |stageCorrE' A.c j ω x x'| ≤ u ^ 16 := by
    intro j hj x
    have e : ∑ x' ∈ Finset.univ.erase x, |stageCorrE' A.c j ω x x'| =
        ∑ x' ∈ Finset.univ.erase x, |A.res F natD ω j (A.c.cell j x) x x'| :=
      Finset.sum_congr rfl fun x' hx' => by
        rw [hhost j hj x x' (Finset.ne_of_mem_erase hx').symm, abs_neg]
    rw [e]
    obtain ⟨b, hb, -⟩ := window_near hk hkL hnp x
    by_cases hbm : b ∈ mk
    · rw [Finset.sum_eq_zero fun x' hx' => by
        rw [hMR.marked j hj b hbm x hb (Finset.ne_of_mem_erase hx').symm, abs_zero]]
      positivity
    obtain ⟨-, hsupp, -, -, hnorm, -⟩ := hres j hj b hbm x hb
    have hcst := (zbound_cost (A.dv F natD ω j) hb (hW.cells j).1).trans (hcost j hj b hbm)
    obtain ⟨-, hop⟩ := hnorm hcst
    obtain ⟨hβ0, hβ1, -⟩ := hsc j hj
    have hcell : ∀ x z, A.c.cell j x = A.c.cell j z ↔ (cg j).cell x = (cg j).cell z :=
      fun x z => by
        rw [hcA j]
        exact hc.grid j x z
    have hcard : ∀ y, ((Finset.univ.filter fun z => A.c.cell j z = A.c.cell j y).card : ℝ) ≤
        Real.sqrt (u / (F.bet j * F.m.im)) ^ 2 := fun y => by
      rw [Finset.filter_congr fun z _ => hcell z y]
      exact glueCells_card (hc.size j hj) y
    have h1 := block_row (A.c.cell j) (Real.sqrt_nonneg (u / (F.bet j * F.m.im)))
      (mul_nonneg hβ0.le (pow_nonneg hu0.le 15)) hcard
      (R := (A.res F natD ω j (A.c.cell j x)).map Complex.ofReal)
      (fun y z hyz => by
        have : A.res F natD ω j (A.c.cell j x) y z = 0 := by
          by_contra hr
          obtain ⟨r1, r2⟩ := hsupp y z hr
          exact hyz (r1.trans r2.symm)
        simp [this])
      (zbound_opNorm hop) x
    simp only [map_apply, Complex.norm_real, Real.norm_eq_abs] at h1
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => abs_nonneg _).trans (h1.trans ?_)
    have h2 : Real.sqrt (u / (F.bet j * F.m.im)) * F.bet j ≤ u := by
      refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) hβ0.le) hu0.le
        two_ne_zero).1 ?_
      rw [mul_pow, Real.sq_sqrt (div_nonneg hu0.le (mul_nonneg hβ0.le hY0.le))]
      have e : u / (F.bet j * F.m.im) * F.bet j ^ 2 = u * (F.bet j / F.m.im) := by
        field_simp
      have h3 : F.bet j / F.m.im ≤ u := by
        rw [div_le_iff₀ hY0]
        have h4 : (1 : ℝ) / 4 ≤ u * F.m.im := by nlinarith
        exact (hb4 j hj).trans h4
      rw [e, sq]
      exact mul_le_mul_of_nonneg_left h3 hu0.le
    calc Real.sqrt (u / (F.bet j * F.m.im)) * (F.bet j * u ^ 15)
        = Real.sqrt (u / (F.bet j * F.m.im)) * F.bet j * u ^ 15 := by ring
      _ ≤ u * u ^ 15 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hu0.le _)
      _ = u ^ 16 := by ring
  have hhostsum : ∀ x : Site L,
      ∑ x' ∈ Finset.univ.erase x, ‖A.host F.m.im F ω x x'‖ ≤
        F.m.im * 4 + ((F.N : ℝ) + 1) * u ^ 16 := by
    intro x
    have h1 : ∀ x' ∈ Finset.univ.erase x, ‖A.host F.m.im F ω x x'‖ ≤
        F.m.im * ‖Anderson2D.hopping L x x'‖ +
          ∑ j ∈ Finset.range (F.N + 1), |stageCorrE' A.c j ω x x'| := fun x' hx' => by
      unfold Asg.host
      rw [zbound_off hY0.ne' _ _ _ (Finset.ne_of_mem_erase hx').symm]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_of_nonneg hY0.le]
      · rw [Complex.norm_real, Real.norm_eq_abs]
        exact Finset.abs_sum_le_sum_abs _ _
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm]
    refine add_le_add (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _).trans (zbound_hop x)) hY0.le) ?_
    have h2 := Finset.sum_le_card_nsmul (Finset.range (F.N + 1))
      (fun j => ∑ x' ∈ Finset.univ.erase x, |stageCorrE' A.c j ω x x'|) (u ^ 16)
      fun j hj => hhostrow j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)) x
    rw [Finset.card_range, nsmul_eq_mul] at h2
    push_cast at h2
    exact h2
  -- a nonzero correction of the square joins two images of one host cell
  have hsq : ∀ (j : ℕ) (y y' : Site np), stageCorrE' (A.cp a) j ω y y' ≠ 0 →
      ∃ x x', Host.inWindow L k (ix a) x ∧ Host.inWindow L k (ix a) x' ∧
        Host.primEmb L k np (ix a) x = y ∧ Host.primEmb L k np (ix a) x' = y' ∧
        A.c.cell j x = A.c.cell j x' := by
    intro j y y' hne
    unfold stageCorrE' at hne
    rw [Matrix.sum_apply] at hne
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hΦ : (A.cp a).Φ j ω q ≠ 0 := fun h0 => hq (by
      rw [h0]
      simp [Anderson2D.CommonJump.install])
    have hsupp : ∀ s t, ((1 / 2 : ℝ) • ((A.cp a).Φ j ω q + ((A.cp a).Φ j ω q)ᵀ)) s t ≠ 0 →
        (A.cp a).cell j s = q ∧ (A.cp a).cell j t = q := fun s t hst => by
      by_cases h1 : (A.cp a).Φ j ω q s t = 0
      · have h2 : (A.cp a).Φ j ω q t s ≠ 0 := fun h2 => hst (by simp [h1, h2])
        exact (hW.phis ω j a q t s h2).symm
      · exact hW.phis ω j a q s t h1
    obtain ⟨hy, hy'⟩ := zbound_install_supp _ _ _ _ hsupp hq
    have himg : ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y := by
      by_contra hn
      push Not at hn
      exact hΦ (hy ▸ hW.phiq ω j a y hn)
    obtain ⟨x, hx, hxy⟩ := himg
    have hcm := hW.cells j
    have ex : (A.cp a).cell j y = A.c.cell j x := hxy ▸ hcm.2.1 a x hx
    have himg' : ∃ x', Host.inWindow L k (ix a) x' ∧ Host.primEmb L k np (ix a) x' = y' := by
      by_contra hn
      push Not at hn
      exact hcm.2.2 a y' hn x (hy'.trans (hy.symm.trans ex))
    obtain ⟨x', hx', hxy'⟩ := himg'
    have ex' : (A.cp a).cell j y' = A.c.cell j x' := hxy' ▸ hcm.2.1 a x' hx'
    exact ⟨x, x', hx, hx', hxy, hxy', ex.symm.trans (hy.trans (hy'.symm.trans ex'))⟩
  have hoff : ∀ y y' : Site np, y ≠ y' →
      (∀ j ∈ Finset.range (F.N + 1), stageCorrE' (A.cp a) j ω y y' = 0) →
      ‖A.prim F.m.im F ω a y y'‖ = F.m.im * ‖Anderson2D.hopping np y y'‖ := by
    intro y y' hyy h0
    unfold Asg.prim
    rw [zbound_off hY0.ne' _ _ _ hyy, Finset.sum_eq_zero h0, Complex.ofReal_zero, add_zero,
      norm_mul, Complex.norm_of_nonneg hY0.le]
  have hprimrow : ∀ y : Site np,
      ∑ y' ∈ Finset.univ.erase y, ‖A.prim F.m.im F ω a y y'‖ ≤ u ^ 18 := by
    intro y
    have hbig : F.m.im * 4 + (F.m.im * 4 + ((F.N : ℝ) + 1) * u ^ 16) ≤ u ^ 18 := by
      have h1 : (F.N : ℝ) + 1 ≤ 63 * u := by
        have := Real.log_le_self hu0.le
        linarith
      have h2 : ((F.N : ℝ) + 1) * u ^ 16 ≤ 63 * u ^ 17 := by
        refine (mul_le_mul_of_nonneg_right h1 (pow_nonneg hu0.le _)).trans (le_of_eq ?_)
        ring
      have h3 : (4 : ℝ) ≤ u ^ 17 := le_trans (by linarith) (le_self_pow₀ hu1 (by norm_num))
      have h4 : 64 * u ^ 17 ≤ u ^ 18 := by
        rw [pow_succ u 17, mul_comm (u ^ 17)]
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hu0.le _)
      linarith
    refine le_trans ?_ hbig
    have hhop : ∑ y' ∈ Finset.univ.erase y, F.m.im * ‖Anderson2D.hopping np y y'‖ ≤ F.m.im * 4 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) fun _ _ _ => norm_nonneg _).trans (zbound_hop y)) hY0.le
    have htail : 0 ≤ F.m.im * 4 + ((F.N : ℝ) + 1) * u ^ 16 := by positivity
    by_cases himg : ∃ x, Host.inWindow L k (ix a) x ∧ Host.primEmb L k np (ix a) x = y
    swap
    · have h1 : ∀ y' ∈ Finset.univ.erase y,
          ‖A.prim F.m.im F ω a y y'‖ = F.m.im * ‖Anderson2D.hopping np y y'‖ := fun y' hy' =>
        hoff y y' (Finset.ne_of_mem_erase hy').symm fun j _ => by
          by_contra hne
          obtain ⟨x, -, hx, -, hxy, -⟩ := hsq j y y' hne
          exact himg ⟨x, hx, hxy⟩
      rw [Finset.sum_congr rfl h1]
      linarith
    obtain ⟨x, hx, hxy⟩ := himg
    obtain ⟨S, hS⟩ : ∃ S : Finset (Site L),
        S = (Finset.univ.erase x).filter fun x' => Host.inWindow L k (ix a) x' := ⟨_, rfl⟩
    have h1 : ∀ y' ∈ Finset.univ.erase y, ‖A.prim F.m.im F ω a y y'‖ ≤
        F.m.im * ‖Anderson2D.hopping np y y'‖ +
          ∑ x' ∈ S.filter (fun x' => Host.primEmb L k np (ix a) x' = y'),
            ‖A.host F.m.im F ω x x'‖ := by
      intro y' hy'
      by_cases h' : ∃ x', Host.inWindow L k (ix a) x' ∧ Host.primEmb L k np (ix a) x' = y'
      · obtain ⟨x', hx', hxy'⟩ := h'
        have hne : x' ≠ x := fun h => Finset.ne_of_mem_erase hy' (by rw [← hxy', ← hxy, h])
        have hmem : x' ∈ S.filter fun x' => Host.primEmb L k np (ix a) x' = y' := by
          simp [hS, hne, hx', hxy']
        have e : A.prim F.m.im F ω a y y' = A.host F.m.im F ω x x' := by
          rw [← hxy, ← hxy']
          exact glue_agree hk hkL hnp hW _ ω a x x' hx hx'
        rw [e]
        exact le_add_of_nonneg_of_le (mul_nonneg hY0.le (norm_nonneg _))
          (Finset.single_le_sum (f := fun x' => ‖A.host F.m.im F ω x x'‖)
            (fun _ _ => norm_nonneg _) hmem)
      · rw [hoff y y' (Finset.ne_of_mem_erase hy').symm fun j _ => by
          by_contra hne
          obtain ⟨-, x', -, hx', -, hxy', -⟩ := hsq j y y' hne
          exact h' ⟨x', hx', hxy'⟩]
        exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add hhop ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      fun _ _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_fiberwise]
    refine (Finset.sum_le_sum_of_subset_of_nonneg (hS ▸ Finset.filter_subset _ _)
      fun _ _ _ => norm_nonneg _).trans (hhostsum x)
  have hreal : RealSym (A.prim F.m.im F ω a) := zbound_realSym _ _ _ _ _
  have hZ1 : 1 ≤ u ^ (4 * B + 200) := Real.one_le_rpow hu1 (by linarith)
  rw [zbound_pow hu0.le]
  refine ⟨hreal, ?_, ?_⟩
  · intro y y' hd
    have hyy : y ≠ y' := fun h => by
      have h0 : Anderson2D.torusDist y y = 0 := by
        simp [Anderson2D.torusDist, Anderson2D.cyclicDist]
      rw [← h, h0, Nat.cast_zero] at hd
      exact absurd hd (not_lt.2 (zero_le_one.trans hZ1))
    have hhop : Anderson2D.hopping np y y' = 0 := by
      by_contra h0
      have h1 : (Anderson2D.torusDist y y' : ℝ) ≤ 1 := by exact_mod_cast host_hopping_range h0
      exact absurd hd (not_lt.2 (h1.trans hZ1))
    have hcorr : ∀ j ∈ Finset.range (F.N + 1), stageCorrE' (A.cp a) j ω y y' = 0 := by
      intro j hj
      have hjN : j ≤ F.N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      by_contra hne
      obtain ⟨x, x', hx, hx', hxy, hxy', hcl⟩ := hsq j y y' hne
      obtain ⟨hβ0, -, hβi⟩ := hsc j hjN
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ℓ = Real.sqrt (u / (F.bet j * F.m.im)) := ⟨_, rfl⟩
      have hβY : 0 < F.bet j * F.m.im := mul_pos hβ0 hY0
      have hβY1 : F.bet j * F.m.im ≤ 1 :=
        (mul_le_mul (hb4 j hjN) hY2 hY0.le (by norm_num)).trans (by norm_num)
      have hq1 : 1 ≤ u / (F.bet j * F.m.im) := (one_le_div hβY).2 (hβY1.trans hu1)
      have hℓ1 : 1 ≤ ℓ := hℓ ▸ Real.one_le_sqrt.2 hq1
      have hℓ0 : 0 < ℓ := by linarith
      have hℓq : ℓ ≤ u / (F.bet j * F.m.im) := by
        have h1 : ℓ ^ 2 = u / (F.bet j * F.m.im) := by
          rw [hℓ, Real.sq_sqrt (by linarith)]
        rw [← h1]
        exact le_self_pow₀ hℓ1 two_ne_zero
      have hq2 : u / (F.bet j * F.m.im) ≤ 2048 * u ^ (4 * B + 62) := by
        have h1 : u / F.m.im ≤ 8 * u := by
          rw [div_le_iff₀ hY0]
          nlinarith
        have e : u / (F.bet j * F.m.im) = u / F.m.im * (F.bet j)⁻¹ := by
          field_simp
        have e2 : 8 * u * (256 * u ^ (4 * B + 61)) = 2048 * u ^ (4 * B + 62) := by
          rw [show 4 * B + 62 = 4 * B + 61 + 1 by ring, Real.rpow_add_one hu0.ne' (4 * B + 61)]
          ring
        rw [e, ← e2]
        exact mul_le_mul h1 hβi (inv_nonneg.2 hβ0.le) (by linarith)
      have hsqP : cP j a y = cP j a y' := by
        have h1 := (hc.cells j).2.1 a x hx
        have h2 := (hc.cells j).2.1 a x' hx'
        rw [hxy] at h1
        rw [hxy'] at h2
        rw [h1, h2, ← hcA j, hcl]
      have hg := hc.prim j hjN a ⟨1, (ℓ ^ 2)⁻¹, 0, 0⟩ (by simp [RespData.h, hℓ])
      unfold Anderson2D.Stage.CellGeom at hg
      have h1 := hg.1 y y' hsqP
      have h2 : Real.sqrt (RespData.h (⟨1, (ℓ ^ 2)⁻¹, 0, 0⟩ : RespData np)) = ℓ⁻¹ := by
        simp only [RespData.h, div_one]
        rw [Real.sqrt_inv, Real.sqrt_sq hℓ0.le]
      rw [h2, div_inv_eq_mul] at h1
      have h3 : (Anderson2D.torusDist y y' : ℝ) ≤ u ^ (4 * B + 200) := by
        refine h1.trans ((mul_le_mul_of_nonneg_right ((le_abs_self _).trans hCc) hℓ0.le).trans ?_)
        refine (mul_le_mul_of_nonneg_left (hℓq.trans hq2) hu0.le).trans ?_
        have e : u * (2048 * u ^ (4 * B + 62)) = 2048 * u ^ (4 * B + 63) := by
          rw [show 4 * B + 63 = 4 * B + 62 + 1 by ring, Real.rpow_add_one hu0.ne' (4 * B + 62)]
          ring
        rw [e]
        exact zbound_absorb hu1 h2048 (by linarith)
      exact absurd hd (not_lt.2 h3)
    have h0 := hoff y y' hyy hcorr
    rw [hhop, norm_zero, mul_zero] at h0
    exact norm_eq_zero.1 h0
  · intro y
    obtain ⟨hβ0, -, hβi⟩ := hsc F.N le_rfl
    have hβ1 : F.bet F.N ≤ 1 := (hb4 F.N le_rfl).trans (by norm_num)
    have hm1 : (F.m / (F.m.im : ℂ)).im = 1 := by
      rw [Complex.div_ofReal_im, div_self hY0.ne']
    have hy : ∀ x, 1 / 2 ≤ (ν x).im ∧ (ν x).im ≤ 2 := fun x => by
      have h1 := (Complex.abs_im_le_norm _).trans (hnear x)
      rw [Complex.sub_im, hm1] at h1
      have h2 := abs_le.1 h1
      constructor <;> linarith [h2.1, h2.2]
    have hν : ‖ν y‖ ≤ 8 * u + 1 := by
      have h1 := (norm_sub_norm_le _ _).trans (hnear y)
      have h2 : ‖F.m / (F.m.im : ℂ)‖ ≤ 8 * u := by
        rw [norm_div, Complex.norm_of_nonneg hY0.le, div_le_iff₀ hY0]
        exact hm.trans (by nlinarith)
      linarith
    have hd := root_diag hreal hβ0 hroot hy hprimrow y
    have hsqrt : F.bet F.N ≤ Real.sqrt (F.bet F.N) := Real.le_sqrt_of_sq_le (by nlinarith)
    have hdiv : u ^ 18 / Real.sqrt (F.bet F.N) ≤ 256 * u ^ (4 * B + 79) := by
      have h1 : u ^ 18 / Real.sqrt (F.bet F.N) ≤ u ^ 18 * (F.bet F.N)⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (inv_anti₀ hβ0 hsqrt) (pow_nonneg hu0.le _)
      refine h1.trans ((mul_le_mul_of_nonneg_left hβi (pow_nonneg hu0.le _)).trans (le_of_eq ?_))
      have e : u ^ (4 * B + 79) = u ^ 18 * u ^ (4 * B + 61) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hu0]
        norm_num
        ring_nf
      rw [e]
      ring
    have hP1 : u ^ 18 ≤ u ^ (4 * B + 79) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hu1 (by push_cast; linarith)
    have hP2 : u ≤ u ^ (4 * B + 79) := by
      have := Real.rpow_le_rpow_of_exponent_le hu1 (show (1 : ℝ) ≤ 4 * B + 79 by linarith)
      rwa [Real.rpow_one] at this
    have hP3 : 1036 * u ^ (4 * B + 79) ≤ u ^ (4 * B + 200) :=
      zbound_absorb hu1 (by linarith) (by linarith)
    have hβν : F.bet F.N * ‖ν y‖ ≤ 8 * u + 1 :=
      (mul_le_mul hβ1 hν (norm_nonneg _) zero_le_one).trans (by linarith)
    have e : 2 * (1 + 2 * u ^ 18 / Real.sqrt (F.bet F.N)) =
        2 + 4 * (u ^ 18 / Real.sqrt (F.bet F.N)) := by ring
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y)]
    have hrow := hprimrow y
    linarith

end AndersonEdge
