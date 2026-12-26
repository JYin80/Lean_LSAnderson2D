module

public import AndersonEdge.Native.SourceRow
public import AndersonEdge.Sources.Quot

/-!
# From the representatives to all sites

§24.2 [sub:native-legs-2]: the bounds (24.6) [eq:G62] at the representatives give the same bounds
with twice the constants at every site, for the site and for a second site, simultaneously in all
coefficients.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

/-- A state at the smallness `ε` is a state at every larger one. -/
private lemma trf_mono {κ ε ε' u h E T σ : ℝ} {Z : Site l → ℝ}
    {U : Matrix (Site l) (Site l) ℂ} {D : Site l → ℝ} {d : RespData l} (hε : 0 < ε)
    (he : ε ≤ ε') (hd : NatState κ ε u h E T σ Z U D d) : NatState κ ε' u h E T σ Z U D d := by
  have hu : 1 ≤ u := hd.scale.base.size
  have hT : 0 ≤ T := by
    have h1 := (Real.log_nonneg hu).trans hd.scale.log_small
    exact nonneg_of_mul_nonneg_right h1 hε
  exact { hd with
    scale := hd.scale.mono hε he hT
    small := ⟨hd.small.1, hd.small.2.trans (Real.rpow_le_rpow_of_exponent_le hu
      (neg_le_neg (one_div_le_one_div_of_le hε he)))⟩ }

/-- Ward's identity: `Im⟨ξ, Gξ⟩ = ‖RGξ‖₂²`, `R = diag √(βy)`, at a positive root of a Hermitian
operator, used for (24.6) [eq:G62]. -/
private lemma trf_ward {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hH : H.IsHermitian) (hβ : 0 ≤ d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ξ : Site l → ℂ) :
    (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = l2sq (Rmat d *ᵥ (d.G *ᵥ ξ)) := by
  obtain ⟨v, hv⟩ : ∃ v, v = d.G *ᵥ ξ := ⟨_, rfl⟩
  rw [← hv]
  have hPv : (H - diagonal fun z => (E : ℂ) + (d.β : ℂ) * d.ν z) *ᵥ v = ξ := by
    rw [← root_pencil_eq, hv, mulVec_mulVec, hG, mul_nonsing_inv _ hν.1, one_mulVec]
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.1 (hH.star_dotProduct_mulVec_comm v v)
  have h1 : (star v ⬝ᵥ (diagonal (fun z => (E : ℂ) + (d.β : ℂ) * d.ν z) *ᵥ v)).im =
      l2sq (Rmat d *ᵥ v) := by
    rw [l2sq, dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hy : 0 ≤ d.y a := (hν.2.2 a).le
    rw [Rmat, mulVec_diagonal, mulVec_diagonal, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (mul_nonneg hβ hy),
      Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow,
      mul_comm, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, RespData.y]
    ring
  rw [star_dotProduct, ← hPv, sub_mulVec, dotProduct_sub, Complex.star_def, Complex.conj_im,
    Complex.sub_im, h0, h1]
  ring

/-- `(∑|v|²)^{1/2}` is the Euclidean norm. -/
private lemma trf_euclid (v : Site l → ℂ) :
    Real.sqrt (l2sq v) = ‖(WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [l2sq]

/-- The triangle inequality and the homogeneity of `(∑|v|²)^{1/2}`. -/
private lemma trf_two (u v : Site l → ℂ) (a : ℂ) :
    Real.sqrt (l2sq (u + a • v)) ≤ Real.sqrt (l2sq u) + ‖a‖ * Real.sqrt (l2sq v) := by
  rw [trf_euclid, trf_euclid, trf_euclid, WithLp.toLp_add, WithLp.toLp_smul, ← norm_smul]
  exact norm_add_le _ _

/-- The two output norms of (24.6) [eq:G62] at `ξ + ae` are at most those at `ξ` plus `|a|` times
those at `e`. -/
private lemma trf_out {c : Site l → ℝ} (hc : ∀ x, 0 < c x) (M : Matrix (Site l) (Site l) ℂ)
    (ξ e : Site l → ℂ) (a : ℂ) :
    Real.sqrt (l2sq (M *ᵥ (ξ + a • e))) + wNorm 4 c (M *ᵥ (ξ + a • e)) ≤
      Real.sqrt (l2sq (M *ᵥ ξ)) + wNorm 4 c (M *ᵥ ξ) +
        ‖a‖ * (Real.sqrt (l2sq (M *ᵥ e)) + wNorm 4 c (M *ᵥ e)) := by
  rw [mulVec_add, mulVec_smul]
  have h1 := trf_two (M *ᵥ ξ) (M *ᵥ e) a
  have h2 := Anderson2D.Probe.detect_wNorm_add 4 (by norm_num) c hc (M *ᵥ ξ)
    (fun x => a * (M *ᵥ e) x)
  rw [Anderson2D.Probe.detect_wNorm_smul 4 (by norm_num) c hc] at h2
  have h3 : (fun x => (M *ᵥ ξ) x + a * (M *ᵥ e) x) = M *ᵥ ξ + a • (M *ᵥ e) := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [h3] at h2
  linarith

/-- `√(p² + c)` grows by at most `r` when `p ≥ 0` grows by at most `r`. -/
private lemma trf_sqrt {p q c r : ℝ} (hp : 0 ≤ p) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (h : p ≤ q + r) : Real.sqrt (p ^ 2 + c) ≤ Real.sqrt (q ^ 2 + c) + r := by
  have hs := Real.sq_sqrt (show 0 ≤ q ^ 2 + c by positivity)
  have hqs : q ≤ Real.sqrt (q ^ 2 + c) := Real.le_sqrt_of_sq_le (by linarith)
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h2 := pow_le_pow_left₀ hp h 2
  have h3 := mul_le_mul_of_nonneg_right hqs hr
  nlinarith

/-- `|∑_b f_bg_b| ≤ cN` when `|f_b| ≤ c` and `∑_b|g_b| ≤ N`. -/
private lemma trf_holder {f g : Site l → ℂ} {c N : ℝ} (hc : 0 ≤ c) (hf : ∀ b, ‖f b‖ ≤ c)
    (hg : ∑ b, ‖g b‖ ≤ N) : ‖f ⬝ᵥ g‖ ≤ c * N := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∑ b, ‖f b * g b‖ ≤ ∑ b, c * ‖g b‖ := Finset.sum_le_sum fun b _ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hf b) (norm_nonneg _)
  rw [← Finset.mul_sum] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hg hc)

/-- The first norm of `Wz + ae_x` is at most `‖Wz‖₁ + |a|`. -/
private lemma trf_first {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) (x : Site l) (z : Fin n → ℂ)
    (a : ℂ) : ∑ b, ‖srcVec W x z a b‖ ≤ (∑ b, ‖(toC W *ᵥ z) b‖) + ‖a‖ := by
  have h1 : ∑ b, ‖(Pi.single x a : Site l → ℂ) b‖ = ‖a‖ := by
    rw [Fintype.sum_eq_single x fun b hb => by rw [Pi.single_eq_of_ne hb, norm_zero],
      Pi.single_eq_same]
  refine (Finset.sum_le_sum fun b _ => ?_).trans
    (Finset.sum_add_distrib.trans_le (add_le_add le_rfl h1.le))
  rw [srcVec, Pi.add_apply]
  exact norm_add_le _ _

omit [NeZero l] in
/-- `Wz + ae_x = (Wz + ae_y) + a(e_x − e_y)`. -/
private lemma trf_move {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) (x y : Site l) (z : Fin n → ℂ)
    (a : ℂ) : srcVec W x z a = srcVec W y z a + a • (Pi.single x 1 - Pi.single y 1) := by
  have e : ∀ v : Site l, (Pi.single v a : Site l → ℂ) = a • Pi.single v 1 := fun v => by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]
  unfold srcVec
  rw [e x, e y, smul_sub]
  abel

/-- The pairing of (24.6) [eq:G62] at the site `x` is the pairing at the site `y` plus one term for
the change of each of the two arguments. -/
private lemma trf_split {n : ℕ} (W : Matrix (Site l) (Fin n) ℝ) (x y : Site l)
    (z z' : Fin n → ℂ) (a a' : ℂ) (M : Matrix (Site l) (Site l) ℂ) :
    star (srcVec W x z' a') ⬝ᵥ (M *ᵥ srcVec W x z a) =
      star (srcVec W y z' a') ⬝ᵥ (M *ᵥ srcVec W y z a) +
        star a' * ((Pi.single x 1 - Pi.single y 1) ⬝ᵥ (M *ᵥ srcVec W x z a)) +
        a * (star (srcVec W y z' a') ⬝ᵥ (M *ᵥ (Pi.single x 1 - Pi.single y 1))) := by
  have he : star (Pi.single x 1 - Pi.single y 1 : Site l → ℂ) =
      Pi.single x 1 - Pi.single y 1 := by
    funext b
    simp only [Pi.star_apply, Pi.sub_apply, Pi.single_apply, star_sub, apply_ite star, star_one,
      star_zero]
  have h1 : star (srcVec W x z' a') ⬝ᵥ (M *ᵥ srcVec W x z a) =
      star (srcVec W y z' a') ⬝ᵥ (M *ᵥ srcVec W x z a) +
        star a' * ((Pi.single x 1 - Pi.single y 1) ⬝ᵥ (M *ᵥ srcVec W x z a)) := by
    rw [trf_move W x y z' a', star_add, star_smul, he, add_dotProduct, smul_dotProduct,
      smul_eq_mul]
  have h2 : star (srcVec W y z' a') ⬝ᵥ (M *ᵥ srcVec W x z a) =
      star (srcVec W y z' a') ⬝ᵥ (M *ᵥ srcVec W y z a) +
        a * (star (srcVec W y z' a') ⬝ᵥ (M *ᵥ (Pi.single x 1 - Pi.single y 1))) := by
    rw [trf_move W x y z a, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [h1, h2]
  ring

omit [NeZero l] in
/-- The one column `e_w` applied to a coefficient. -/
private lemma trf_site (w : Site l) (z : Fin 1 → ℂ) :
    toC (siteCol w) *ᵥ z = Pi.single w (z 0) := by
  funext y
  simp only [mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    toC, siteCol, Matrix.map_apply, Pi.single_apply]
  split_ifs <;> simp

/-- The two sites of the maps `D_xz(a, b) = ae_x + be_z` of (24.6) [eq:G62] may be exchanged. -/
private lemma trf_swap {d : RespData l} {ϖ : ℝ} {m : ℕ} {S : ℕ → ℝ} {v w : Site l}
    (h : SourceFirst d ϖ m S (siteCol w) v) : SourceFirst d ϖ m S (siteCol v) w := by
  have hv : ∀ (z : Fin 1 → ℂ) (a : ℂ),
      srcVec (siteCol v) w z a = srcVec (siteCol w) v (fun _ => a) (z 0) := fun z a => by
    unfold srcVec
    rw [trf_site, trf_site, add_comm]
  have hn : ∀ (p : Site l) (z : Fin 1 → ℂ), ∑ y, ‖(toC (siteCol p) *ᵥ z) y‖ = ‖z 0‖ :=
    fun p z => by
      rw [trf_site, Fintype.sum_eq_single p fun b hb => by rw [Pi.single_eq_of_ne hb, norm_zero],
        Pi.single_eq_same]
  have hN : ∀ (z : Fin 1 → ℂ) (a : ℂ), (∑ y, ‖(toC (siteCol v) *ᵥ z) y‖) + ‖a‖ =
      (∑ y, ‖(toC (siteCol w) *ᵥ fun _ : Fin 1 => a) y‖) + ‖z 0‖ := fun z a => by
    rw [hn, hn, add_comm]
  simp only [SourceFirst] at h ⊢
  intro i z a
  refine ⟨fun j hj A hA => ?_, fun j hj1 hj z' a' => ?_⟩
  · rw [hv, hN]
    exact (h i (fun _ => a) (z 0)).1 j hj A hA
  · rw [hv z a, hv z' a', hN z a, hN z' a']
    exact (h i (fun _ => a) (z 0)).2 j hj1 hj (fun _ => a') (z' 0)

end

/-- (24.6) [eq:G62] is monotone in the constants, in the order and in the regularizer. -/
theorem sourceFirst_mono {l : ℕ} [NeZero l] {n : ℕ} {d : RespData l} {ϖ ϖ' : ℝ} {m m' : ℕ}
    {S S' : ℕ → ℝ} {W : Matrix (Site l) (Fin n) ℝ} {x : Site l} (h : SourceFirst d ϖ m S W x)
    (hm : m' ≤ m) (hϖ : ϖ ≤ ϖ') (hS : ∀ j, 0 ≤ S j ∧ S j ≤ S' j) :
    SourceFirst d ϖ' m' S' W x := by
  have hF : ∀ (z : Fin n → ℂ) (a : ℂ),
      Real.sqrt ((star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im +
          ϖ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2) ≤
        Real.sqrt ((star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im +
          ϖ' * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2) := fun z a =>
    Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_right hϖ (sq_nonneg _)))
  simp only [SourceFirst] at h ⊢
  intro i z a
  refine ⟨fun j hj A hA => ?_, fun j hj1 hj z' a' => ?_⟩
  · exact ((h i z a).1 j (hj.trans hm) A hA).trans
      (mul_le_mul (hS j).2 (hF z a) (Real.sqrt_nonneg _) ((hS j).1.trans (hS j).2))
  · have h0 : 0 ≤ S' j := (hS j).1.trans (hS j).2
    exact ((h i z a).2 j hj1 (hj.trans hm) z' a').trans
      (mul_le_mul (mul_le_mul (hS j).2 (hF z a) (Real.sqrt_nonneg _) h0) (hF z' a')
        (Real.sqrt_nonneg _) (mul_nonneg h0 (Real.sqrt_nonneg _)))

/-- The transfer of (24.6) [eq:G62] from the representative `o(x)` to the site `x`, for every real
coefficient space `W` and a regularizer at least `e^{−T/100}`. -/
theorem sourceFirst_site (κ B : ℝ) (hκ : 3 ≤ κ) (m : ℕ) (hB : 24 * m + 108 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T ϖ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (d : RespData l) (o : Site l → Site l) (n : ℕ) (W : Matrix (Site l) (Fin n) ℝ) (S : ℕ → ℝ),
    NatState κ ε u h E T 0 Z U 0 d → LabelMap h (labSpace B T) o → (∀ j, 1 ≤ S j) →
    Real.exp (-(T / 100)) ≤ ϖ → ∀ x : Site l, SourceFirst d ϖ m S W (o x) →
      SourceFirst d ϖ m (fun j => 2 * S j) W x := by
  obtain ⟨ε₁, h1, H1⟩ := srcMove_out κ B hκ m hB
  obtain ⟨ε₂, h2, H2⟩ := srcMove_form κ B hκ (by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith)
  obtain ⟨ε₃, h3, H3⟩ := srcMove_pair κ B hκ m hB
  have hε : 0 < min (min ε₁ ε₂) (min ε₃ (1 / 16)) :=
    lt_min (lt_min h1 h2) (lt_min h3 (by norm_num))
  refine ⟨_, hε, fun l _ u h E T ϖ Z U d o n W S hd ho hS hϖ x hx => ?_⟩
  have d₁ := trf_mono hε ((min_le_left _ _).trans (min_le_left _ _)) hd
  have d₂ := trf_mono hε ((min_le_left _ _).trans (min_le_right _ _)) hd
  have d₃ := trf_mono hε ((min_le_right _ _).trans (min_le_left _ _)) hd
  have d₄ := trf_mono hε ((min_le_right _ _).trans (min_le_right _ _)) hd
  have hu : 16 ≤ u := by
    have := d₄.scale.large
    rwa [one_div_one_div] at this
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have hT : 16 ≤ T := by linarith [d₄.scale.log_small]
  -- the small factor and the loss of the metric
  obtain ⟨t, ht⟩ : ∃ t, t = Real.exp (-(T / 2)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.exp_pos _
  have ht8 : t ≤ 1 / 8 := by
    have h9 : (8 : ℝ) ≤ Real.exp (T / 2) := by linarith [Real.add_one_le_exp (T / 2)]
    rw [ht, Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h9
  obtain ⟨w, hw⟩ : ∃ w, w = Real.exp (T / 200) := ⟨_, rfl⟩
  have hw0 : 0 < w := hw ▸ Real.exp_pos _
  have hwt : w * Real.exp (-T) ≤ t := by
    rw [hw, ht, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hwwt : w * w * Real.exp (-T) ≤ t := by
    rw [hw, ht, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  have hwϖ : (w⁻¹) ^ 2 ≤ ϖ := by
    refine le_trans (le_of_eq ?_) hϖ
    rw [hw, ← Real.exp_neg, ← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have hϖ0 : 0 ≤ ϖ := (Real.exp_pos _).le.trans hϖ
  have hmass : ∀ a, 0 < d.mass a := fun a => by
    have hdm : 0 < d.m := by rw [hd.mass]; linarith
    exact mul_pos (div_pos hd.width.1 hdm) (pow_pos (hd.root.2.2 a) 2)
  obtain ⟨e, he⟩ : ∃ e : Site l → ℂ, e = Pi.single x 1 - Pi.single (o x) 1 := ⟨_, rfl⟩
  -- Ward's identity at the state
  have hH : (respHam Z + U + diagonal fun x => (((0 : Site l → ℝ) x : ℝ) : ℂ)).IsHermitian := by
    have hD : ∀ V : Site l → ℝ, (diagonal fun x => ((V x : ℝ) : ℂ)).IsHermitian := fun V =>
      isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (V x))
    exact ((Probe.realSym_hopping.1.add (hD Z)).add hd.pert.real.1).add (hD 0)
  have hward := trf_ward hH hd.width.1.le hd.root hd.res
  have hform : Real.sqrt (l2sq (Rmat d *ᵥ (d.G *ᵥ e))) ≤ Real.exp (-T) := by
    have h4 := H2 l u h E T _ Z U d o d₂ rfl ho x
    rw [← he, hward] at h4
    refine (Real.sqrt_le_sqrt h4).trans_eq ?_
    rw [show Real.exp (-(2 * T)) = Real.exp (-T) ^ 2 by
      rw [← Real.exp_natCast_mul]; exact congrArg Real.exp (by push_cast; ring)]
    exact Real.sqrt_sq (Real.exp_pos _).le
  -- the metric at the two sites
  have key : ∀ (z : Fin n → ℂ) (a : ℂ),
      Real.sqrt ((star (srcVec W (o x) z a) ⬝ᵥ (d.G *ᵥ srcVec W (o x) z a)).im +
          ϖ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2) ≤
        (1 + t) * Real.sqrt ((star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im +
          ϖ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2) ∧
      (∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖ ≤
        w * Real.sqrt ((star (srcVec W x z a) ⬝ᵥ (d.G *ᵥ srcVec W x z a)).im +
          ϖ * ((∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖) ^ 2) := by
    intro z a
    obtain ⟨N, hN⟩ : ∃ N, N = (∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖ := ⟨_, rfl⟩
    have haN : ‖a‖ ≤ N :=
      hN ▸ le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hN0 : 0 ≤ N := (norm_nonneg a).trans haN
    rw [← hN, hward, hward]
    obtain ⟨p, hp⟩ : ∃ p : Site l → ℝ, p = fun v =>
      Real.sqrt (l2sq (Rmat d *ᵥ (d.G *ᵥ srcVec W v z a))) := ⟨_, rfl⟩
    have hp0 : ∀ v, 0 ≤ p v := fun v => by rw [hp]; exact Real.sqrt_nonneg _
    have hp2 : ∀ v, l2sq (Rmat d *ᵥ (d.G *ᵥ srcVec W v z a)) = p v ^ 2 := fun v => by
      rw [hp]
      exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)).symm
    rw [hp2, hp2]
    have hmet : N ≤ w * Real.sqrt (p x ^ 2 + ϖ * N ^ 2) := by
      have h4 : w⁻¹ * N ≤ Real.sqrt (p x ^ 2 + ϖ * N ^ 2) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [mul_pow]
        exact (mul_le_mul_of_nonneg_right hwϖ (sq_nonneg _)).trans
          (le_add_of_nonneg_left (sq_nonneg _))
      rwa [inv_mul_le_iff₀ hw0] at h4
    have htri : p (o x) ≤ p x + ‖a‖ * Real.exp (-T) := by
      have h4 : srcVec W (o x) z a = srcVec W x z a + (-a) • e := by
        rw [trf_move W x (o x) z a, ← he, neg_smul, add_neg_cancel_right]
      have h5 := trf_two (Rmat d *ᵥ (d.G *ᵥ srcVec W x z a)) (Rmat d *ᵥ (d.G *ᵥ e)) (-a)
      rw [← mulVec_smul, ← mulVec_smul, ← mulVec_add, ← mulVec_add, ← h4, norm_neg] at h5
      rw [hp]
      exact h5.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hform (norm_nonneg _)))
    refine ⟨?_, hmet⟩
    refine (trf_sqrt (hp0 _) (mul_nonneg hϖ0 (sq_nonneg _))
      (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) htri).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add le_rfl ?_
    refine (mul_le_mul_of_nonneg_right (haN.trans hmet) (Real.exp_pos _).le).trans ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hwt (Real.sqrt_nonneg _)
  -- the outputs and the pairings
  simp only [SourceFirst] at hx ⊢
  intro i z a
  obtain ⟨k1, k2⟩ := key z a
  refine ⟨fun j hj A hA => ?_, fun j hj1 hj z' a' => ?_⟩
  · have hout := H1 l u h E T _ Z U d o d₁ rfl ho i j hj A hA x
    have hrep := (hx i z a).1 j hj A hA
    rw [← he] at hout
    have hsplit := trf_out hmass (Rmat d * derIter (Return.chord (ellOf d) i) j A)
      (srcVec W (o x) z a) e a
    have hmv : srcVec W (o x) z a + a • e = srcVec W x z a := by
      rw [he, ← trf_move W x (o x) z a]
    rw [hmv] at hsplit
    refine hsplit.trans ?_
    obtain ⟨N, hN⟩ : ∃ N, N = (∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖ := ⟨_, rfl⟩
    have haN : ‖a‖ ≤ N :=
      hN ▸ le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    rw [← hN] at k1 k2 hrep ⊢
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.sqrt ((star (srcVec W x z a) ⬝ᵥ
        (d.G *ᵥ srcVec W x z a)).im + ϖ * N ^ 2) := ⟨_, rfl⟩
    rw [← hQ] at k1 k2 ⊢
    have hQ0 : 0 ≤ Q := hQ ▸ Real.sqrt_nonneg _
    have hSj := hS j
    have hmove : ‖a‖ * Real.exp (-T) ≤ t * Q := by
      refine (mul_le_mul_of_nonneg_right (haN.trans k2) (Real.exp_pos _).le).trans ?_
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right hwt hQ0
    have hsum : t * Q + S j * ((1 + t) * Q) ≤ 2 * S j * Q := by
      have h4 : t + S j * (1 + t) ≤ 2 * S j := by
        have h5 := mul_le_mul_of_nonneg_right hSj (show 0 ≤ 1 - t by linarith)
        have h6 : t ≤ 1 - t := by linarith
        linarith
      have h7 := mul_le_mul_of_nonneg_right h4 hQ0
      linarith
    refine le_trans ?_ hsum
    rw [add_comm (t * Q)]
    exact add_le_add (hrep.trans (mul_le_mul_of_nonneg_left k1 (by linarith)))
      ((mul_le_mul_of_nonneg_left hout (norm_nonneg _)).trans hmove)
  · obtain ⟨k3, k4⟩ := key z' a'
    have hrep := (hx i z a).2 j hj1 hj z' a'
    have hpair := H3 l u h E T _ Z U d o d₃ rfl ho i j hj1 hj x
    rw [trf_split W x (o x) z z' a a']
    obtain ⟨M, hM⟩ : ∃ M, M = derIter (Return.chord (ellOf d) i) j d.G := ⟨_, rfl⟩
    rw [← hM] at hrep hpair ⊢
    obtain ⟨N, hN⟩ : ∃ N, N = (∑ y, ‖(toC W *ᵥ z) y‖) + ‖a‖ := ⟨_, rfl⟩
    obtain ⟨N', hN'⟩ : ∃ N', N' = (∑ y, ‖(toC W *ᵥ z') y‖) + ‖a'‖ := ⟨_, rfl⟩
    have haN : ‖a‖ ≤ N :=
      hN ▸ le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have haN' : ‖a'‖ ≤ N' :=
      hN' ▸ le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => norm_nonneg _)
    have hN0 : 0 ≤ N := (norm_nonneg a).trans haN
    have hN0' : 0 ≤ N' := (norm_nonneg a').trans haN'
    have hfirst : ∑ b, ‖srcVec W x z a b‖ ≤ N := hN ▸ trf_first W x z a
    have hfirst' : ∑ b, ‖star (srcVec W (o x) z' a') b‖ ≤ N' := by
      simp only [Pi.star_apply, norm_star]
      exact hN' ▸ trf_first W (o x) z' a'
    rw [← hN] at k1 k2 hrep ⊢
    rw [← hN'] at k3 k4 hrep ⊢
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = Real.sqrt ((star (srcVec W x z a) ⬝ᵥ
        (d.G *ᵥ srcVec W x z a)).im + ϖ * N ^ 2) := ⟨_, rfl⟩
    obtain ⟨Q', hQ'⟩ : ∃ Q', Q' = Real.sqrt ((star (srcVec W x z' a') ⬝ᵥ
        (d.G *ᵥ srcVec W x z' a')).im + ϖ * N' ^ 2) := ⟨_, rfl⟩
    rw [← hQ] at k1 k2 ⊢
    rw [← hQ'] at k3 k4 ⊢
    have hQ0 : 0 ≤ Q := hQ ▸ Real.sqrt_nonneg _
    have hQ0' : 0 ≤ Q' := hQ' ▸ Real.sqrt_nonneg _
    have hSj := hS j
    have hrow : ‖e ⬝ᵥ (M *ᵥ srcVec W x z a)‖ ≤ Real.exp (-T) * N := by
      have h4 : e ⬝ᵥ (M *ᵥ srcVec W x z a) = (M x - M (o x)) ⬝ᵥ srcVec W x z a := by
        rw [he, sub_dotProduct, single_one_dotProduct, single_one_dotProduct, sub_dotProduct]
        simp only [mulVec]
      rw [h4]
      exact trf_holder (Real.exp_pos _).le (fun b => (hpair b).2) hfirst
    have hcol : ‖star (srcVec W (o x) z' a') ⬝ᵥ (M *ᵥ e)‖ ≤ Real.exp (-T) * N' := by
      rw [dotProduct_comm]
      refine trf_holder (Real.exp_pos _).le (fun b => ?_) hfirst'
      rw [he, mulVec_sub, mulVec_single_one, mulVec_single_one]
      exact (hpair b).1
    rw [← he]
    have hsum : S j * ((1 + t) * Q) * ((1 + t) * Q') + 2 * (Real.exp (-T) * N * N') ≤
        2 * S j * Q * Q' := by
      have h4 : Real.exp (-T) * N * N' ≤ t * (Q * Q') := by
        have h5 : N * N' ≤ w * Q * (w * Q') :=
          mul_le_mul k2 k4 hN0' (mul_nonneg hw0.le hQ0)
        have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos (-T)).le
        have h7 := mul_le_mul_of_nonneg_right hwwt (mul_nonneg hQ0 hQ0')
        linarith
      have h8 : S j * ((1 + t) * (1 + t)) + 2 * t ≤ 2 * S j := by
        have h9 : (1 + t) * (1 + t) ≤ 2 - 2 * t := by
          have := mul_le_mul_of_nonneg_left ht8 ht0.le
          linarith
        have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ S j by linarith)
        have h11 := mul_le_mul_of_nonneg_right hSj ht0.le
        linarith
      have h12 := mul_le_mul_of_nonneg_right h8 (mul_nonneg hQ0 hQ0')
      linarith
    refine le_trans ?_ hsum
    rw [two_mul (Real.exp (-T) * N * N'), ← add_assoc]
    refine (norm_add₃_le ..).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · exact hrep.trans (mul_le_mul (mul_le_mul_of_nonneg_left k1 (by linarith)) k3
        (Real.sqrt_nonneg _) (mul_nonneg (by linarith) (mul_nonneg (by linarith) hQ0)))
    · rw [norm_mul, norm_star]
      refine (mul_le_mul haN' hrow (norm_nonneg _) hN0').trans_eq (by ring)
    · rw [norm_mul]
      exact (mul_le_mul haN hcol (norm_nonneg _) hN0).trans_eq (by ring)

/-- The transfer of (24.6) [eq:G62] in the second site `z` of a pair `(x, z)`, whose column is
`siteCol z`. -/
theorem sourceFirst_col (κ B : ℝ) (hκ : 3 ≤ κ) (m : ℕ) (hB : 24 * m + 108 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T ϖ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (d : RespData l) (o : Site l → Site l) (S : ℕ → ℝ),
    NatState κ ε u h E T 0 Z U 0 d → LabelMap h (labSpace B T) o → (∀ j, 1 ≤ S j) →
    Real.exp (-(T / 100)) ≤ ϖ → ∀ x z : Site l, SourceFirst d ϖ m S (siteCol (o z)) x →
      SourceFirst d ϖ m (fun j => 2 * S j) (siteCol z) x := by
  obtain ⟨ε, hε, H⟩ := sourceFirst_site κ B hκ m hB
  refine ⟨ε, hε, fun l _ u h E T ϖ Z U d o S hd ho hS hϖ x z hx => ?_⟩
  exact trf_swap (H l u h E T ϖ Z U d o 1 (siteCol x) S hd ho hS hϖ z (trf_swap hx))

end AndersonEdge
