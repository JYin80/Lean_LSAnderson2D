module

public import AndersonEdge.Native.Moment
public import AndersonEdge.Returns.PatchBlocks

/-!
# The change of a site in the source estimates

§24.2 [sub:native-legs-2]: for the four chords and the spacing `e^{−BT}` with `B ≥ 24m + 108`, the
outputs, the form and the pairings of positive order at `e_x − e_{o(x)}` are at most `e^{−T}`.
-/

@[expose] public section

open Matrix
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Spatial

noncomputable section

namespace AndersonEdge

section

variable {l : ℕ} [NeZero l]

omit [NeZero l] in
/-- The two names of the periodic max distance give the same number. -/
private lemma src_dist_def (x y : Site l) : Anderson2D.torusDist x y = torusDist x y := by
  simp only [Anderson2D.torusDist, Anderson2D.cyclicDist, torusDist, cyclicDist]

/-- The periodic max distance is at most the side of the torus. -/
private lemma src_le_side (a b : Site l) : torusDist a b ≤ l := by
  have h : ∀ c e : ZMod l, cyclicDist c e ≤ l := fun c e =>
    (min_le_left _ _).trans (ZMod.val_lt _).le
  exact max_le (h _ _) (h _ _)

/-- A `2π`-periodic function with Lipschitz constant one, at the angles of two points of one
circle. -/
private lemma src_circ {f : ℝ → ℝ} (hf : Function.Periodic f (2 * Real.pi))
    (hL : LipschitzWith 1 f) (a b : ZMod l) :
    |f (2 * Real.pi * (a.val : ℝ) / l) - f (2 * Real.pi * (b.val : ℝ) / l)| ≤
      2 * Real.pi * (cyclicDist a b : ℝ) / l := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have key : ∀ a b : ZMod l,
      |f (2 * Real.pi * (a.val : ℝ) / l) - f (2 * Real.pi * (b.val : ℝ) / l)| ≤
        2 * Real.pi * ((a - b).val : ℝ) / l := by
    intro a b
    have h1 : a.val = (b.val + (a - b).val) % l := by rw [← ZMod.val_add, add_sub_cancel]
    obtain ⟨q, hq⟩ : ∃ q, q = (b.val + (a - b).val) / l := ⟨_, rfl⟩
    have h2 : a.val + l * q = b.val + (a - b).val := by
      rw [h1, hq]
      exact Nat.mod_add_div _ _
    have h3 : (a.val : ℝ) = (b.val : ℝ) + ((a - b).val : ℝ) - l * q := by
      have : ((a.val + l * q : ℕ) : ℝ) = ((b.val + (a - b).val : ℕ) : ℝ) := by rw [h2]
      push_cast at this
      linarith
    have h4 : 2 * Real.pi * (a.val : ℝ) / l =
        2 * Real.pi * ((b.val : ℝ) + (a - b).val) / l - q * (2 * Real.pi) := by
      rw [h3]
      field_simp
    rw [h4, hf.sub_nat_mul_eq q]
    have h5 := hL.dist_le_mul (2 * Real.pi * ((b.val : ℝ) + (a - b).val) / l)
      (2 * Real.pi * (b.val : ℝ) / l)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at h5
    refine h5.trans_eq ?_
    rw [show 2 * Real.pi * ((b.val : ℝ) + (a - b).val) / l - 2 * Real.pi * (b.val : ℝ) / l =
      2 * Real.pi * ((a - b).val : ℝ) / l by ring]
    exact abs_of_nonneg (by positivity)
  have h1 := key a b
  have h2 := key b a
  rw [abs_sub_comm] at h2
  unfold cyclicDist
  rcases min_cases (a - b).val (b - a).val with ⟨h, -⟩ | ⟨h, -⟩
  · rw [h]
    exact h1
  · rw [h]
    exact h2

/-- The four chord coordinates are `ℓ⁻¹`-Lipschitz in the periodic max distance, §24.2
[sub:native-legs-2]. -/
private lemma src_chord (ℓ : ℝ) (hℓ : 0 < ℓ) (i : Fin 4) (a b : Site l) :
    |Return.chord ℓ i a - Return.chord ℓ i b| ≤ (torusDist a b : ℝ) / ℓ := by
  have hl : (0 : ℝ) < l := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne l)
  have hk : 0 < (l : ℝ) / (2 * Real.pi * ℓ) := by positivity
  have key : ∀ f : ℝ → ℝ, Function.Periodic f (2 * Real.pi) → LipschitzWith 1 f →
      ∀ c e : ZMod l, cyclicDist c e ≤ torusDist a b →
      (l : ℝ) / (2 * Real.pi * ℓ) *
          |f (2 * Real.pi * (c.val : ℝ) / l) - f (2 * Real.pi * (e.val : ℝ) / l)| ≤
        (torusDist a b : ℝ) / ℓ := by
    intro f hf hL c e hce
    refine (mul_le_mul_of_nonneg_left (src_circ hf hL c e) hk.le).trans ?_
    have h1 : (cyclicDist c e : ℝ) ≤ torusDist a b := by exact_mod_cast hce
    calc (l : ℝ) / (2 * Real.pi * ℓ) * (2 * Real.pi * (cyclicDist c e : ℝ) / l)
        = (cyclicDist c e : ℝ) / ℓ := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h1 hℓ.le
  unfold Return.chord
  rw [← mul_sub, abs_mul, abs_of_pos hk]
  fin_cases i
  · exact key _ Real.cos_periodic Real.lipschitzWith_cos _ _ (le_max_left _ _)
  · exact key _ Real.sin_periodic Real.lipschitzWith_sin _ _ (le_max_left _ _)
  · exact key _ Real.cos_periodic Real.lipschitzWith_cos _ _ (le_max_right _ _)
  · exact key _ Real.sin_periodic Real.lipschitzWith_sin _ _ (le_max_right _ _)

/-- The entries of `∂^jA` are `(w_a − w_b)^jA_ab`. -/
private lemma src_der (w : Site l → ℝ) (j : ℕ) (A : Matrix (Site l) (Site l) ℂ) (a b : Site l) :
    derIter w j A a b = ((w a - w b : ℝ) : ℂ) ^ j * A a b := by
  induction j with
  | zero => simp [derIter]
  | succ j ih =>
    rw [derIter, Function.iterate_succ_apply']
    change der w (derIter w j A) a b = _
    simp only [der, diagR, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, ih]
    push_cast
    ring

/-- A state at the smallness `ε` is a state at every larger one. -/
private lemma src_mono {κ ε ε' u h E T σ : ℝ} {Z : Site l → ℝ}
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

/-- The kernel `G` of a state is symmetric, since the operator is real symmetric. -/
private lemma src_symm {κ ε u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hd : NatState κ ε u h E T σ Z U D d) (x y : Site l) :
    d.G x y = d.G y x := by
  have hop : (Anderson2D.hopping l)ᵀ = Anderson2D.hopping l := by
    ext a b
    have h₁ : ∀ e : Site l, (a = b + e) ↔ (b = a - e) := fun e => by
      constructor <;> rintro rfl <;> abel
    have h₂ : ∀ e : Site l, (a = b - e) ↔ (b = a + e) := fun e => by
      constructor <;> rintro rfl <;> abel
    simp only [transpose_apply, Anderson2D.hopping, of_apply, h₁, h₂]
    ring
  have hU : Uᵀ = U := by
    ext a b
    have h1 := hd.pert.real.1.apply a b
    rw [transpose_apply, ← h1]
    exact (Complex.conj_eq_iff_im.2 (hd.pert.real.2 b a)).symm
  have hG : (d.G)ᵀ = d.G := by
    rw [hd.res, transpose_nonsing_inv]
    simp only [fieldPencil, respHam, transpose_sub, transpose_add, transpose_smul, transpose_one,
      diagonal_transpose, hop, hU]
  exact congrFun (congrFun hG y) x

/-- Ward's identity for a vector: `Im⟨ξ, Gξ⟩ = β∑_a y_a|(Gξ)_a|²` at a positive root of a
Hermitian operator, used for (24.6) [eq:G62]. -/
private lemma src_ward {H : Matrix (Site l) (Site l) ℂ} {E : ℝ} {d : RespData l}
    (hH : H.IsHermitian) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) (ξ : Site l → ℂ) :
    (star ξ ⬝ᵥ (d.G *ᵥ ξ)).im = d.β * ∑ a, d.y a * ‖(d.G *ᵥ ξ) a‖ ^ 2 := by
  obtain ⟨v, hv⟩ : ∃ v, v = d.G *ᵥ ξ := ⟨_, rfl⟩
  rw [← hv]
  have hPv : (H - diagonal fun z => (E : ℂ) + (d.β : ℂ) * d.ν z) *ᵥ v = ξ := by
    rw [← root_pencil_eq, hv, mulVec_mulVec, hG, mul_nonsing_inv _ hν.1, one_mulVec]
  have h0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 :=
    Complex.conj_eq_iff_im.1 (hH.star_dotProduct_mulVec_comm v v)
  have h1 : (star v ⬝ᵥ (diagonal (fun z => (E : ℂ) + (d.β : ℂ) * d.ν z) *ᵥ v)).im =
      d.β * ∑ a, d.y a * ‖v a‖ ^ 2 := by
    rw [Finset.mul_sum, dotProduct, Complex.im_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, Complex.star_def, mul_left_comm, Complex.conj_mul',
      ← Complex.ofReal_pow, mul_comm, Complex.im_ofReal_mul]
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, RespData.y]
    ring
  rw [star_dotProduct, ← hPv, sub_mulVec, dotProduct_sub, Complex.star_def, Complex.conj_im,
    Complex.sub_im, h0, h1]
  ring

/-- The squared `ℓ²` norm of `R_sf`, `R_s = diag √(βy)`, in (24.6) [eq:G62]. -/
private lemma src_two (d : RespData l) (hβ : 0 ≤ d.β) (hy : ∀ a, 0 ≤ d.y a) (f : Site l → ℂ) :
    l2sq (Rmat d *ᵥ f) = d.β * ∑ a, d.y a * ‖f a‖ ^ 2 := by
  rw [l2sq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Rmat, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (mul_nonneg hβ (hy a)),
    mul_assoc]

/-- The weighted `4`-norm of `R_sf` in (24.6) [eq:G62]: the powers of `y` cancel the weight. -/
private lemma src_four (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (f : Site l → ℂ) :
    wNorm 4 d.mass (Rmat d *ᵥ f) = (d.β * d.m * ∑ a, ‖f a‖ ^ 4) ^ (1 / 4 : ℝ) := by
  rw [wNorm, Finset.mul_sum]
  refine congrArg (fun t : ℝ => t ^ (1 / 4 : ℝ)) (Finset.sum_congr rfl fun a _ => ?_)
  have ha := hy a
  rw [show (1 : ℝ) - 4 / 2 = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, Rmat,
    mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, show Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (mul_nonneg hβ.le ha.le)],
    RespData.mass, RespData.h]
  field_simp

/-- A sum over the torus split at the strip `h|x − a| ≤ 10r` of §24.2 [sub:native-legs-2]: the
strip has scaled area at most `441r²`. -/
private lemma src_split {h r c₁ c₂ : ℝ} (hh : 0 < h) (hr : 0 ≤ r) (hhr : h ≤ r) (hc₁ : 0 ≤ c₁)
    (hc₂ : 0 ≤ c₂) (x : Site l) (F : Site l → ℝ)
    (h1 : ∀ a, h * torusDist x a ≤ 10 * r → F a ≤ c₁)
    (h2 : ∀ a, 10 * r < h * torusDist x a → F a ≤ c₂) :
    h ^ 2 * ∑ a, F a ≤ 441 * r ^ 2 * c₁ + (h * l) ^ 2 * c₂ := by
  classical
  obtain ⟨S, hS⟩ : ∃ S, S = Finset.univ.filter fun a => h * torusDist x a ≤ 10 * r := ⟨_, rfl⟩
  have hcard : h ^ 2 * (S.card : ℝ) ≤ 441 * r ^ 2 := by
    have h3 := natStrip_area hh (r := 10 * r) (by positivity) x
    rw [← hS] at h3
    refine h3.trans ?_
    have h4 : (2 * (10 * r) + h) ^ 2 ≤ (21 * r) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    rw [mul_pow] at h4
    norm_num at h4 ⊢
    linarith
  have hin : ∑ a ∈ S, F a ≤ S.card * c₁ := by
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun a ha => h1 a ?_
    rw [hS] at ha
    exact (Finset.mem_filter.1 ha).2
  have hout : ∑ a ∈ Sᶜ, F a ≤ (l : ℝ) ^ 2 * c₂ := by
    have h3 : ∑ a ∈ Sᶜ, F a ≤ Sᶜ.card * c₂ := by
      rw [← nsmul_eq_mul]
      refine Finset.sum_le_card_nsmul _ _ _ fun a ha => h2 a ?_
      rw [Finset.mem_compl, hS, Finset.mem_filter] at ha
      exact not_le.1 fun hle => ha ⟨Finset.mem_univ _, hle⟩
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ hc₂)
    have h6 := Finset.card_le_univ Sᶜ
    rw [Fintype.card_prod, ZMod.card] at h6
    rw [sq]
    exact_mod_cast h6
  calc h ^ 2 * ∑ a, F a = h ^ 2 * (∑ a ∈ S, F a) + h ^ 2 * (∑ a ∈ Sᶜ, F a) := by
        rw [← mul_add, Finset.sum_add_sum_compl]
    _ ≤ h ^ 2 * (S.card * c₁) + h ^ 2 * ((l : ℝ) ^ 2 * c₂) := by gcongr
    _ = h ^ 2 * S.card * c₁ + (h * l) ^ 2 * c₂ := by ring
    _ ≤ 441 * r ^ 2 * c₁ + (h * l) ^ 2 * c₂ := by gcongr

/-- The radius `r = δ^{1/8}` of the strip at the spacing `δ = e^{−BT}`, §24.2
[sub:native-legs-2]. -/
private lemma src_delta {B T δ : ℝ} (hB : 108 ≤ B) (hT : 16 ≤ T) (hδ : δ = labSpace B T) :
    δ ^ (1 / 8 : ℝ) = Real.exp (-(B * T) / 8) ∧ 0 < δ ^ (1 / 8 : ℝ) ∧
      δ ^ (1 / 8 : ℝ) ≤ 1 / 17 ∧ 3 * δ ≤ δ ^ (1 / 8 : ℝ) ∧ δ ^ 2 ≤ δ ^ (1 / 8 : ℝ) := by
  have e8 : δ ^ (1 / 8 : ℝ) = Real.exp (-(B * T) / 8) := by
    rw [hδ, labSpace, ← Real.exp_mul]
    ring_nf
  have hr0 : 0 < δ ^ (1 / 8 : ℝ) := e8 ▸ Real.exp_pos _
  have hBT : 108 * T ≤ B * T := mul_le_mul_of_nonneg_right hB (by linarith)
  have hr17 : δ ^ (1 / 8 : ℝ) ≤ 1 / 17 := by
    rw [e8]
    have h1 : (17 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
    refine (Real.exp_le_exp.2 (show -(B * T) / 8 ≤ -T by linarith)).trans ?_
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) h1
  have h8 : (δ ^ (1 / 8 : ℝ)) ^ 8 = δ := by
    rw [e8, hδ, labSpace, ← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have h3 : 3 * δ ≤ δ ^ (1 / 8 : ℝ) := by
    have h4 : (δ ^ (1 / 8 : ℝ)) ^ 7 ≤ (1 / 17) ^ 7 := pow_le_pow_left₀ hr0.le hr17 7
    have h5 : (δ ^ (1 / 8 : ℝ)) ^ 8 = (δ ^ (1 / 8 : ℝ)) ^ 7 * δ ^ (1 / 8 : ℝ) := pow_succ _ _
    have h6 := mul_le_mul_of_nonneg_right h4 hr0.le
    rw [← h5, h8] at h6
    norm_num at h6 ⊢
    linarith
  have hδ0 : 0 < δ := hδ ▸ Real.exp_pos _
  have hδ1 : δ ≤ 1 := by
    rw [hδ, labSpace, Real.exp_le_one_iff]
    linarith
  refine ⟨e8, hr0, hr17, h3, ?_⟩
  have h7 : δ ^ 2 ≤ δ := by
    rw [sq]
    exact mul_le_of_le_one_left hδ0.le hδ1
  linarith

/-- The two output norms of (24.6) [eq:G62] of a column which is at most `4e^T` on the strip
`h|x − a| ≤ 10δ^{1/8}` and at most `2e^{−9T}` outside it. -/
private lemma src_norms {κ ε u h E T σ : ℝ} {Z : Site l → ℝ} {U : Matrix (Site l) (Site l) ℂ}
    {D : Site l → ℝ} {d : RespData l} (hd : NatState κ ε u h E T σ Z U D d) (hu : 16 ≤ u)
    (hT : 16 ≤ T) {B δ : ℝ} (hB : 108 ≤ B) (hδ : δ = labSpace B T) (hh : h ≤ δ ^ 2) (x : Site l)
    (f : Site l → ℂ)
    (hnear : ∀ a, h * torusDist x a ≤ 10 * δ ^ (1 / 8 : ℝ) → ‖f a‖ ≤ 4 * Real.exp T)
    (hfar : ∀ a, 10 * δ ^ (1 / 8 : ℝ) < h * torusDist x a → ‖f a‖ ≤ 2 * Real.exp (-(9 * T))) :
    l2sq (Rmat d *ᵥ f) ≤ Real.exp (-T) ^ 4 ∧
      wNorm 4 d.mass (Rmat d *ᵥ f) ≤ Real.exp (-T) ^ 2 := by
  have hh0 : 0 < h := hd.scale.base.mesh.1
  have hβ : 0 < d.β := hd.width.1
  have hβu : d.β ≤ h ^ 2 / u := hd.width.2
  have hu0 : 0 < u := by linarith
  have hm : 0 < d.m := by rw [hd.mass]; exact hu0
  have hy : ∀ z, 0 < d.y z := fun z => hd.root.2.2 z
  obtain ⟨e8, hr0, -, -, hδr⟩ := src_delta hB hT hδ
  have hhr : h ≤ δ ^ (1 / 8 : ℝ) := hh.trans hδr
  obtain ⟨q, hq⟩ : ∃ q, q = Real.exp (-T) := ⟨_, rfl⟩
  have hq0 : 0 < q := hq ▸ Real.exp_pos _
  have eT : Real.exp T = q⁻¹ := by rw [hq, Real.exp_neg, inv_inv]
  have e9 : Real.exp (-(9 * T)) = q ^ 9 := by
    rw [hq, ← Real.exp_natCast_mul]
    exact congrArg Real.exp (by push_cast; ring)
  have hw : (112912 : ℝ) ≤ Real.exp T := by
    have h1 : (2.7 : ℝ) ^ 16 ≤ Real.exp 1 ^ 16 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 16
    rw [← Real.exp_natCast_mul] at h1
    exact le_trans (by norm_num) (h1.trans (Real.exp_le_exp.2 (by push_cast; linarith)))
  have hq1 : 112912 * q ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hw hq0.le
    rwa [eT, inv_mul_cancel₀ hq0.ne'] at h1
  have hq2 : q ≤ 1 := by linarith
  have hr2 : (δ ^ (1 / 8 : ℝ)) ^ 2 ≤ q ^ 27 := by
    rw [e8, hq, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hB (show 0 ≤ T by linarith)
    push_cast
    linarith
  have hS : (h * l) ^ 2 ≤ (q⁻¹) ^ 12 := by
    have h1 : h * l ≤ (q⁻¹) ^ 6 := by
      refine hd.scale.side.2.trans_eq ?_
      rw [← eT, ← Real.exp_natCast_mul]
      norm_num
    refine (pow_le_pow_left₀ (mul_nonneg hh0.le (Nat.cast_nonneg l)) h1 2).trans_eq ?_
    rw [← pow_mul]
  have hsum : ∀ p : ℕ, h ^ 2 * ∑ a, ‖f a‖ ^ p ≤
      441 * q ^ 27 * (4 * q⁻¹) ^ p + (q⁻¹) ^ 12 * (2 * q ^ 9) ^ p := by
    intro p
    have h1 := src_split (c₁ := (4 * q⁻¹) ^ p) (c₂ := (2 * q ^ 9) ^ p) hh0 hr0.le hhr
      (by positivity) (by positivity) x (fun a => ‖f a‖ ^ p)
      (fun a ha => pow_le_pow_left₀ (norm_nonneg _) (eT ▸ hnear a ha) p)
      (fun a ha => pow_le_pow_left₀ (norm_nonneg _) (e9 ▸ hfar a ha) p)
    refine h1.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr2 (by norm_num))
        (by positivity)
    · exact mul_le_mul_of_nonneg_right hS (by positivity)
  constructor
  · rw [src_two d hβ.le (fun a => (hy a).le) f, ← hq]
    have hyq : ∀ a, d.y a ≤ 2 * q⁻¹ := fun a => by
      have h1 : d.y a = (d.G a a).im := by rw [RespData.y, hd.root.2.1 a, hd.res]
      have h2 := (one_div_pos.2 (hy a)).le
      have h3 := Complex.im_le_norm (d.G a a)
      rw [← eT]
      linarith [hd.cap a a]
    have h2 : h ^ 2 * ∑ a, ‖f a‖ ^ 2 ≤ 7056 * q ^ 25 + 4 * q ^ 6 := by
      refine (hsum 2).trans_eq ?_
      field_simp
      ring
    have hX : 0 ≤ ∑ a, ‖f a‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc d.β * ∑ a, d.y a * ‖f a‖ ^ 2 ≤ h ^ 2 / u * (2 * q⁻¹ * ∑ a, ‖f a‖ ^ 2) := by
          rw [Finset.mul_sum (a := 2 * q⁻¹)]
          refine mul_le_mul hβu (Finset.sum_le_sum fun a _ =>
            mul_le_mul_of_nonneg_right (hyq a) (sq_nonneg _))
            (Finset.sum_nonneg fun a _ => mul_nonneg (hy a).le (sq_nonneg _)) (by positivity)
      _ = 2 * q⁻¹ * (h ^ 2 * ∑ a, ‖f a‖ ^ 2) / u := by ring
      _ ≤ 2 * q⁻¹ * (7056 * q ^ 25 + 4 * q ^ 6) / 16 := by gcongr
      _ = q ^ 4 * (882 * q ^ 20 + q / 2) := by
          field_simp
          ring
      _ ≤ q ^ 4 * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h3 : q ^ 20 ≤ q := pow_le_of_le_one hq0.le hq2 (by norm_num)
          linarith
      _ = q ^ 4 := mul_one _
  · rw [src_four d hm hβ hy f, ← hq]
    have hβm : d.β * d.m ≤ h ^ 2 := by
      rw [hd.mass]
      calc d.β * u ≤ h ^ 2 / u * u := mul_le_mul_of_nonneg_right hβu hu0.le
        _ = h ^ 2 := by field_simp
    have h2 : h ^ 2 * ∑ a, ‖f a‖ ^ 4 ≤ 112896 * q ^ 23 + 16 * q ^ 24 := by
      refine (hsum 4).trans_eq ?_
      field_simp
      ring
    have h3 : d.β * d.m * ∑ a, ‖f a‖ ^ 4 ≤ (q ^ 2) ^ 4 := by
      refine (mul_le_mul_of_nonneg_right hβm
        (Finset.sum_nonneg fun _ _ => by positivity)).trans (h2.trans ?_)
      have h4 : q ^ 24 ≤ q ^ 23 := pow_le_pow_of_le_one hq0.le hq2 (by norm_num)
      have h5 : q ^ 23 = q ^ 22 * q := pow_succ _ _
      have h6 : q ^ 22 ≤ q ^ 8 := pow_le_pow_of_le_one hq0.le hq2 (by norm_num)
      have h7 := mul_le_mul_of_nonneg_left hq1 (pow_nonneg hq0.le 22)
      rw [show (q ^ 2) ^ 4 = q ^ 8 by ring]
      linarith
    have h4 := Real.rpow_le_rpow (mul_nonneg (mul_nonneg hβ.le hm.le)
      (Finset.sum_nonneg fun _ _ => by positivity)) h3 (show (0 : ℝ) ≤ 1 / 4 by norm_num)
    refine h4.trans_eq ?_
    rw [show (1 / 4 : ℝ) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
    exact Real.pow_rpow_inv_natCast (sq_nonneg q) (by norm_num)

/-- The entries of `∂^jA`, `A = G` or `G^*`, used in §24.2 [sub:native-legs-2] for orders `j ≤ m`:
near `x` each of the columns `x` and `o(x)` alone, and far from `x` their difference. -/
private lemma src_entry (κ B : ℝ) (hκ : 3 ≤ κ) (m : ℕ) (hB : 24 * m + 108 ≤ B) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T 0 Z U 0 d →
    δ = labSpace B T → h ≤ δ ^ 2 → LabelMap h δ o →
    16 ≤ u ∧ 16 ≤ T ∧ ∀ (i : Fin 4), ∀ j ≤ m,
    ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)), ∀ x a : Site l,
      (h * torusDist x a ≤ 10 * δ ^ (1 / 8 : ℝ) →
        ‖derIter (Return.chord (ellOf d) i) j A a x‖ ≤
            (11 * δ ^ (1 / 8 : ℝ) / u) ^ j * (2 * Real.exp T) ∧
          ‖derIter (Return.chord (ellOf d) i) j A a (o x)‖ ≤
            (11 * δ ^ (1 / 8 : ℝ) / u) ^ j * (2 * Real.exp T)) ∧
      (10 * δ ^ (1 / 8 : ℝ) < h * torusDist x a →
        ‖derIter (Return.chord (ellOf d) i) j A a x -
            derIter (Return.chord (ellOf d) i) j A a (o x)‖ ≤ 2 * Real.exp (-(9 * T))) := by
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hB108 : (108 : ℝ) ≤ B := by linarith
  obtain ⟨_, ε₁, -, h₁, H₁⟩ := natRow_ratio κ (B / 4 - 18) B hκ (by linarith) (by linarith)
  have h₂ : 0 < 1 / ((m : ℝ) + 16) := by positivity
  have hε : 0 < min ε₁ (1 / ((m : ℝ) + 16)) := lt_min h₁ h₂
  refine ⟨_, hε, fun l _ u h E T δ Z U d o hd hδ hh ho => ?_⟩
  have d₁ := src_mono hε (min_le_left _ _) hd
  have d₂ := src_mono hε (min_le_right _ _) hd
  have hum : (m : ℝ) + 16 ≤ u := by
    have := d₂.scale.large
    rwa [one_div_one_div] at this
  have hu : 16 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := by
    rw [Real.le_log_iff_exp_le hu0]
    linarith [Real.exp_one_lt_d9]
  have hTm : (m : ℝ) + 16 ≤ T := by
    have h3 := d₂.scale.log_small
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at h3
    have h4 := mul_le_mul_of_nonneg_right hΛ (show (0 : ℝ) ≤ (m : ℝ) + 16 by positivity)
    linarith
  have hT : 16 ≤ T := by linarith
  refine ⟨hu, hT, fun i j hj A hA x a => ?_⟩
  obtain ⟨-, hr0, hr17, h3δ, -⟩ := src_delta hB108 hT hδ
  have hh0 : 0 < h := hd.scale.base.mesh.1
  have hδ0 : 0 < δ := hδ ▸ Real.exp_pos _
  obtain ⟨w, hwd⟩ : ∃ w : Site l → ℝ, w = Return.chord (ellOf d) i := ⟨_, rfl⟩
  rw [← hwd]
  have hm : 0 < d.m := by rw [hd.mass]; exact hu0
  -- the chord between two sites
  have hlip : ∀ a b : Site l, |w a - w b| ≤ h * torusDist a b / u := by
    intro a b
    have hdh : 0 < d.h := div_pos hd.width.1 hm
    have hell : 0 < ellOf d := by
      unfold ellOf
      exact one_div_pos.2 (Real.sqrt_pos.2 hdh)
    have hs : Real.sqrt d.h ≤ h / u := by
      rw [Real.sqrt_le_left (by positivity), RespData.h, hd.mass, div_pow, div_le_iff₀ hu0]
      calc d.β ≤ h ^ 2 / u := hd.width.2
        _ = h ^ 2 / u ^ 2 * u := by field_simp
    rw [hwd]
    refine (src_chord _ hell i a b).trans ?_
    rw [ellOf, div_div_eq_mul_div, div_one]
    calc (torusDist a b : ℝ) * Real.sqrt d.h ≤ torusDist a b * (h / u) :=
          mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
      _ = h * torusDist a b / u := by ring
  have htri : ∀ a b c : Site l, (torusDist a c : ℝ) ≤ torusDist a b + torusDist b c := by
    intro a b c
    have := Anderson2D.Return.transferSquares_torusDist_triangle a b c
    rw [src_dist_def, src_dist_def, src_dist_def] at this
    exact_mod_cast this
  have hcom : ∀ a b : Site l, torusDist a b = torusDist b a := fun a b => by
    rw [← src_dist_def, ← src_dist_def, Anderson2D.Return.transferSquares_torusDist_comm]
  have hox : h * torusDist x (o x) ≤ 3 * δ := ho.near hh x
  -- the entries of `G` and of its adjoint
  have hG : ∀ a b : Site l, ‖d.G a b‖ ≤ 2 * Real.exp T := fun a b =>
    (le_add_of_nonneg_right (one_div_pos.2 (hd.root.2.2 a)).le).trans (hd.cap a b)
  have hAG : (∀ a b : Site l, ‖A a b‖ ≤ 2 * Real.exp T) ∧
      ∀ a b c : Site l, ‖A a b - A a c‖ = ‖d.G b a - d.G c a‖ := by
    rcases hA with rfl | hA
    · refine ⟨hG, fun a b c => ?_⟩
      rw [src_symm hd a b, src_symm hd a c]
    · rw [Set.mem_singleton_iff.1 hA]
      refine ⟨fun a b => ?_, fun a b c => ?_⟩
      · rw [conjTranspose_apply, norm_star]
        exact hG b a
      · rw [conjTranspose_apply, conjTranspose_apply, ← star_sub, norm_star]
  obtain ⟨hAcap, hAdiff⟩ := hAG
  refine ⟨fun hnear => ?_, fun hfar => ?_⟩
  · have hax : h * torusDist a x ≤ 10 * δ ^ (1 / 8 : ℝ) := by rw [hcom]; exact hnear
    have key : ∀ b : Site l, h * torusDist a b ≤ 11 * δ ^ (1 / 8 : ℝ) →
        ‖derIter w j A a b‖ ≤ (11 * δ ^ (1 / 8 : ℝ) / u) ^ j * (2 * Real.exp T) := by
      intro b hb
      rw [src_der, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      have h4 : |w a - w b| ≤ 11 * δ ^ (1 / 8 : ℝ) / u :=
        (hlip a b).trans (div_le_div_of_nonneg_right hb hu0.le)
      exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) h4 j) (hAcap a b) (norm_nonneg _)
        (by positivity)
    refine ⟨key x (by linarith), key (o x) ?_⟩
    have h5 := mul_le_mul_of_nonneg_left (htri a x (o x)) hh0.le
    linarith
  · have hrc : rowCoef h E δ Z (0 : Site l → ℝ) o x = 1 := by
      unfold rowCoef
      exact dite_eq_right fun ⟨b, hb, _⟩ => hb (Pi.zero_apply b)
    have hGd : ‖A a x - A a (o x)‖ ≤ Real.exp (-((B / 4 - 18) * T)) := by
      have h4 := (H₁ l u h E T 0 δ Z U 0 d o d₁ hδ hh ho x a).1 hfar
      rw [hrc, one_mul] at h4
      rw [hAdiff]
      exact h4
    have hW : ∀ a b : Site l, |w a - w b| ≤ Real.exp (6 * T) := by
      intro a b
      refine (hlip a b).trans ((div_le_self (by positivity) (by linarith)).trans ?_)
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.2 (src_le_side a b)) hh0.le).trans
        hd.scale.side.2
    have hdw : |w a - w x - (w a - w (o x))| ≤ 3 * δ := by
      have e : w a - w x - (w a - w (o x)) = w (o x) - w x := by ring
      rw [e]
      refine (hlip (o x) x).trans ?_
      rw [hcom]
      exact (div_le_self (by positivity) (by linarith)).trans hox
    have hW1 : 1 ≤ Real.exp (6 * T) := Real.one_le_exp (by linarith)
    have e : derIter w j A a x - derIter w j A a (o x) =
        ((w a - w x : ℝ) : ℂ) ^ j * (A a x - A a (o x)) +
          ((((w a - w x) ^ j - (w a - w (o x)) ^ j : ℝ)) : ℂ) * A a (o x) := by
      rw [src_der, src_der]
      push_cast
      ring
    have hP : ‖((w a - w x : ℝ) : ℂ) ^ j * (A a x - A a (o x))‖ ≤ Real.exp (-(9 * T)) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hW a x) j) hGd (norm_nonneg _)
        (by positivity)).trans ?_
      rw [← Real.exp_natCast_mul, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 hj
      have h4 := mul_le_mul_of_nonneg_right (show (j : ℝ) * 24 + 108 ≤ B by linarith)
        (show 0 ≤ T by linarith)
      linarith
    have hQ : ‖((((w a - w x) ^ j - (w a - w (o x)) ^ j : ℝ)) : ℂ) * A a (o x)‖ ≤
        Real.exp (-(9 * T)) := by
      have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 hj
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have h4 : |(w a - w x) ^ j - (w a - w (o x)) ^ j| ≤ 3 * δ * j * Real.exp (6 * T) ^ j := by
        refine (abs_pow_sub_pow_le _ _ _).trans ?_
        refine mul_le_mul (mul_le_mul_of_nonneg_right hdw hj0) ?_ (by positivity) (by positivity)
        exact (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _))
          (max_le (hW a x) (hW a (o x))) _).trans (pow_le_pow_right₀ hW1 (Nat.sub_le j 1))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul h4 (hAcap a (o x)) (norm_nonneg _) (by positivity)).trans ?_
      have h6 : (6 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
      have hje : (j : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
      calc 3 * δ * j * Real.exp (6 * T) ^ j * (2 * Real.exp T)
          = 6 * j * (δ * Real.exp (6 * T) ^ j * Real.exp T) := by ring
        _ ≤ Real.exp T * Real.exp T * (δ * Real.exp (6 * T) ^ j * Real.exp T) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul h6 hje hj0 (Real.exp_pos _).le
        _ = Real.exp (T + T + (-(B * T) + (j : ℝ) * (6 * T) + T)) := by
            rw [hδ, labSpace, ← Real.exp_natCast_mul]
            simp only [Real.exp_add]
        _ ≤ Real.exp (-(9 * T)) := by
            refine Real.exp_le_exp.2 ?_
            have h7 := mul_le_mul_of_nonneg_right (show (j : ℝ) * 6 + 12 ≤ B by linarith)
              (show 0 ≤ T by linarith)
            linarith
    rw [e, two_mul]
    exact (norm_add_le _ _).trans (add_le_add hP hQ)

/-- The column `x` minus the column `o(x)` of a matrix. -/
private lemma src_col (M : Matrix (Site l) (Site l) ℂ) (x y a : Site l) :
    (M *ᵥ (Pi.single x 1 - Pi.single y 1)) a = M a x - M a y := by
  rw [mulVec_sub, mulVec_single_one, mulVec_single_one]
  simp only [Pi.sub_apply, Matrix.col_apply]

end

/-- The outputs of (24.6) [eq:G62] at `e_x − e_{o(x)}` before the marks, orders `j ≤ m`, the four
chords and both orientations. -/
theorem srcMove_out (κ B : ℝ) (hκ : 3 ≤ κ) (m : ℕ) (hB : 24 * m + 108 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T 0 Z U 0 d →
    δ = labSpace B T → LabelMap h δ o → ∀ (i : Fin 4), ∀ j ≤ m,
    ∀ A ∈ ({d.G, d.Gᴴ} : Set (Matrix (Site l) (Site l) ℂ)), ∀ x : Site l,
      Real.sqrt (l2sq ((Rmat d * derIter (Return.chord (ellOf d) i) j A) *ᵥ
          (Pi.single x 1 - Pi.single (o x) 1))) +
        wNorm 4 d.mass ((Rmat d * derIter (Return.chord (ellOf d) i) j A) *ᵥ
          (Pi.single x 1 - Pi.single (o x) 1)) ≤ Real.exp (-T) := by
  obtain ⟨ε, hε, H⟩ := src_entry κ B hκ m hB
  refine ⟨ε, hε, fun l _ u h E T δ Z U d o hd hδ ho i j hj A hA x => ?_⟩
  rcases lt_or_ge (δ ^ 2) h with hh | hh
  · rw [ho.all hh, id, sub_self, mulVec_zero]
    have h1 : l2sq (0 : Site l → ℂ) = 0 := by simp [l2sq]
    have h2 : wNorm 4 d.mass (0 : Site l → ℂ) = 0 := by
      simp [wNorm, Real.zero_rpow (show (4 : ℝ) ≠ 0 by norm_num)]
    rw [h1, h2, Real.sqrt_zero, add_zero]
    exact (Real.exp_pos _).le
  · obtain ⟨hu, hT, K⟩ := H l u h E T δ Z U d o hd hδ hh ho
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hB108 : (108 : ℝ) ≤ B := by linarith
    obtain ⟨-, hr0, hr17, -, -⟩ := src_delta hB108 hT hδ
    have hu0 : 0 < u := by linarith
    have hρ1 : 11 * δ ^ (1 / 8 : ℝ) / u ≤ 1 := by
      rw [div_le_one hu0]
      linarith
    rw [← mulVec_mulVec]
    have hf := fun a => src_col (derIter (Return.chord (ellOf d) i) j A) x (o x) a
    obtain ⟨h2, h4⟩ := src_norms hd hu hT hB108 hδ hh x
      (derIter (Return.chord (ellOf d) i) j A *ᵥ (Pi.single x 1 - Pi.single (o x) 1))
      (fun a ha => by
        obtain ⟨k1, k2⟩ := (K i j hj A hA x a).1 ha
        have k3 : (11 * δ ^ (1 / 8 : ℝ) / u) ^ j * (2 * Real.exp T) ≤ 2 * Real.exp T :=
          mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) hρ1)
        rw [hf]
        exact (norm_sub_le _ _).trans ((add_le_add (k1.trans k3) (k2.trans k3)).trans_eq (by ring)))
      (fun a ha => by
        rw [hf]
        exact (K i j hj A hA x a).2 ha)
    have h5 : Real.sqrt (l2sq (Rmat d *ᵥ (derIter (Return.chord (ellOf d) i) j A *ᵥ
        (Pi.single x 1 - Pi.single (o x) 1)))) ≤ Real.exp (-T) ^ 2 := by
      refine (Real.sqrt_le_sqrt h2).trans_eq ?_
      rw [show Real.exp (-T) ^ 4 = (Real.exp (-T) ^ 2) ^ 2 by ring]
      exact Real.sqrt_sq (sq_nonneg _)
    refine (add_le_add h5 h4).trans ?_
    have h6 : 2 * Real.exp (-T) ≤ 1 := by
      have h7 : (2 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
      have h8 := mul_le_mul_of_nonneg_right h7 (Real.exp_pos (-T)).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h8
    have h9 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-T)).le
    linarith

/-- The form `⟨ξ, (Im G)ξ⟩` of (24.6) [eq:G62] at `ξ = e_x − e_{o(x)}`, by Ward's identity. -/
theorem srcMove_form (κ B : ℝ) (hκ : 3 ≤ κ) (hB : 108 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T 0 Z U 0 d →
    δ = labSpace B T → LabelMap h δ o → ∀ x : Site l,
      (star (Pi.single x 1 - Pi.single (o x) 1 : Site l → ℂ) ⬝ᵥ
        (d.G *ᵥ (Pi.single x 1 - Pi.single (o x) 1))).im ≤ Real.exp (-(2 * T)) := by
  obtain ⟨ε, hε, H⟩ := src_entry κ B hκ 0 (by push_cast; linarith)
  refine ⟨ε, hε, fun l _ u h E T δ Z U d o hd hδ ho x => ?_⟩
  rcases lt_or_ge (δ ^ 2) h with hh | hh
  · rw [ho.all hh, id, sub_self, mulVec_zero, dotProduct_zero, Complex.zero_im]
    exact (Real.exp_pos _).le
  · obtain ⟨hu, hT, K⟩ := H l u h E T δ Z U d o hd hδ hh ho
    have e0 : ∀ (w : Site l → ℝ) (A : Matrix (Site l) (Site l) ℂ), derIter w 0 A = A :=
      fun w A => Function.iterate_zero_apply (der w) A
    have hf := fun a => src_col d.G x (o x) a
    have h2 := (src_norms hd hu hT hB hδ hh x
      (d.G *ᵥ (Pi.single x 1 - Pi.single (o x) 1))
      (fun a ha => by
        obtain ⟨k1, k2⟩ := (K 0 0 le_rfl d.G (Set.mem_insert _ _) x a).1 ha
        rw [e0, pow_zero, one_mul] at k1 k2
        rw [hf]
        exact (norm_sub_le _ _).trans ((add_le_add k1 k2).trans_eq (by ring)))
      (fun a ha => by
        have k := (K 0 0 le_rfl d.G (Set.mem_insert _ _) x a).2 ha
        rw [e0] at k
        rw [hf]
        exact k)).1
    have hH : (respHam Z + U + diagonal fun x => (((0 : Site l → ℝ) x : ℝ) : ℂ)).IsHermitian := by
      have hD : ∀ V : Site l → ℝ, (diagonal fun x => ((V x : ℝ) : ℂ)).IsHermitian := fun V =>
        isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (V x))
      exact ((Probe.realSym_hopping.1.add (hD Z)).add hd.pert.real.1).add (hD 0)
    rw [src_ward hH hd.root hd.res,
      ← src_two d hd.width.1.le (fun a => (hd.root.2.2 a).le)]
    refine h2.trans ?_
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)

/-- The entries of `∂^jG`, `1 ≤ j ≤ m`, change by at most `e^{−T}` when a site is replaced by its
representative; at `j = 0` there is no such bound because of the pole at coinciding points,
§24.2 [sub:native-legs-2]. -/
theorem srcMove_pair (κ B : ℝ) (hκ : 3 ≤ κ) (m : ℕ) (hB : 24 * m + 108 ≤ B) : ∃ ε : ℝ, 0 < ε ∧
    ∀ (l : ℕ) [NeZero l] (u h E T δ : ℝ) (Z : Site l → ℝ) (U : Matrix (Site l) (Site l) ℂ)
    (d : RespData l) (o : Site l → Site l), NatState κ ε u h E T 0 Z U 0 d →
    δ = labSpace B T → LabelMap h δ o → ∀ (i : Fin 4) (j : ℕ), 1 ≤ j → j ≤ m → ∀ x z : Site l,
      ‖derIter (Return.chord (ellOf d) i) j d.G z x -
          derIter (Return.chord (ellOf d) i) j d.G z (o x)‖ ≤ Real.exp (-T) ∧
        ‖derIter (Return.chord (ellOf d) i) j d.G x z -
          derIter (Return.chord (ellOf d) i) j d.G (o x) z‖ ≤ Real.exp (-T) := by
  obtain ⟨ε, hε, H⟩ := src_entry κ B hκ m hB
  refine ⟨ε, hε, fun l _ u h E T δ Z U d o hd hδ ho i j hj1 hj x z => ?_⟩
  obtain ⟨w, hwd⟩ : ∃ w : Site l → ℝ, w = Return.chord (ellOf d) i := ⟨_, rfl⟩
  rw [← hwd]
  have hsw : ∀ a b : Site l, derIter w j d.G a b = (-1) ^ j * derIter w j d.G b a := by
    intro a b
    rw [src_der, src_der, src_symm hd a b, ← mul_assoc, ← mul_pow]
    push_cast
    ring
  have first : ‖derIter w j d.G z x - derIter w j d.G z (o x)‖ ≤ Real.exp (-T) := by
    rcases lt_or_ge (δ ^ 2) h with hh | hh
    · rw [ho.all hh, id, sub_self, norm_zero]
      exact (Real.exp_pos _).le
    · obtain ⟨hu, hT, K⟩ := H l u h E T δ Z U d o hd hδ hh ho
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hB108 : (108 : ℝ) ≤ B := by linarith
      obtain ⟨e8, hr0, hr17, -, -⟩ := src_delta hB108 hT hδ
      have hu0 : 0 < u := by linarith
      have hρ1 : 11 * δ ^ (1 / 8 : ℝ) / u ≤ 1 := by
        rw [div_le_one hu0]
        linarith
      have K' := K i j hj d.G (Set.mem_insert _ _) x z
      rw [← hwd] at K'
      rcases le_or_gt (h * torusDist x z) (10 * δ ^ (1 / 8 : ℝ)) with hz | hz
      · obtain ⟨k1, k2⟩ := K'.1 hz
        have k3 : (11 * δ ^ (1 / 8 : ℝ) / u) ^ j ≤ 11 * δ ^ (1 / 8 : ℝ) / u :=
          pow_le_of_le_one (by positivity) hρ1 (Nat.one_le_iff_ne_zero.1 hj1)
        have k4 : (11 * δ ^ (1 / 8 : ℝ) / u) ^ j * (2 * Real.exp T) ≤
            11 * δ ^ (1 / 8 : ℝ) / 16 * (2 * Real.exp T) :=
          mul_le_mul_of_nonneg_right
            (k3.trans (div_le_div_of_nonneg_left (by positivity) (by norm_num) hu)) (by positivity)
        refine (norm_sub_le _ _).trans ((add_le_add (k1.trans k4) (k2.trans k4)).trans ?_)
        have k5 : (3 : ℝ) ≤ Real.exp T := by linarith [Real.add_one_le_exp T]
        calc 11 * δ ^ (1 / 8 : ℝ) / 16 * (2 * Real.exp T) +
              11 * δ ^ (1 / 8 : ℝ) / 16 * (2 * Real.exp T)
            ≤ 3 * (δ ^ (1 / 8 : ℝ) * Real.exp T) := by
              have := mul_nonneg hr0.le (Real.exp_pos T).le
              linarith
          _ ≤ Real.exp T * (δ ^ (1 / 8 : ℝ) * Real.exp T) :=
              mul_le_mul_of_nonneg_right k5 (mul_nonneg hr0.le (Real.exp_pos T).le)
          _ = Real.exp (T + (-(B * T) / 8 + T)) := by
              rw [e8]
              simp only [Real.exp_add]
          _ ≤ Real.exp (-T) := by
              refine Real.exp_le_exp.2 ?_
              have := mul_le_mul_of_nonneg_right hB108 (show 0 ≤ T by linarith)
              linarith
      · refine (K'.2 hz).trans ?_
        have k5 : (2 : ℝ) ≤ Real.exp (8 * T) := by linarith [Real.add_one_le_exp (8 * T)]
        refine (mul_le_mul_of_nonneg_right k5 (Real.exp_pos _).le).trans_eq ?_
        rw [← Real.exp_add]
        exact congrArg Real.exp (by ring)
  refine ⟨first, ?_⟩
  rw [hsw x z, hsw (o x) z, ← mul_sub, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact first

end AndersonEdge
