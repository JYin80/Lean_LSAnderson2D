module

public import Anderson2D.Growth.Exterior
public import Anderson2D.Resp.Discard
public import Anderson2D.Ward
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Deterministic steps of the rank approximation

The retained space of a patch, the discarded vectors, the change of `‖RGv‖²`, `‖RGv‖⁴_{4,c}` and
of a bilinear entry across a restoration, and the splitting of an increment into a low-rank part
and a small part, for (32.10) [growth:increments].
-/

@[expose] public section

open Matrix MeasureTheory
open Anderson2D Anderson2D.Flow Anderson2D.Return Anderson2D.Unif
open Anderson2D.Probe Anderson2D.TwoGauss Anderson2D.Resp
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Anderson2D.Growth

/-! ### Rank -/

/-- A matrix of rank `r` over a field is a product through `r` coordinates. -/
theorem increment_rank_factor {K : Type*} [Field K] {n : Type*} [Finite n] (A : Matrix n n K) :
    ∃ (X : Matrix n (Fin A.rank) K) (Y : Matrix (Fin A.rank) n K), A = X * Y := by
  classical
  have _ : Fintype n := Fintype.ofFinite n
  have hr : Module.finrank K (LinearMap.range A.mulVecLin) = A.rank := A.finrank_range_mulVecLin
  let b : Module.Basis (Fin A.rank) K (LinearMap.range A.mulVecLin) :=
    (Module.finBasis K (LinearMap.range A.mulVecLin)).reindex (finCongr hr)
  have hmem : ∀ j, A *ᵥ Pi.single j 1 ∈ LinearMap.range A.mulVecLin := fun j =>
    ⟨Pi.single j 1, rfl⟩
  refine ⟨of fun i k => (b k : n → K) i, of fun k j => b.repr ⟨_, hmem j⟩ k, ?_⟩
  ext i j
  have hs := b.sum_repr ⟨_, hmem j⟩
  have h1 := congrArg (fun w : LinearMap.range A.mulVecLin => (w : n → K) i) hs
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at h1
  have e : (A *ᵥ Pi.single j 1) i = A i j := by
    simp [mulVec, dotProduct, Pi.single_apply]
  rw [Matrix.mul_apply, ← e, ← h1]
  exact Finset.sum_congr rfl fun k _ => by simp only [of_apply]; ring

/-! ### The Gram matrix of `RG` -/

variable {l : ℕ} [NeZero l]

/-- `(RG)*(RG) = Im G` at a positive root (Ward's identity, §4): its entries are real. -/
theorem increment_gram_real {H : Matrix (Site l) (Site l) ℂ} (hH : RealSym H) {E : ℝ}
    (d : RespData l) (hβ : 0 < d.β) (hν : IsPositiveRoot H E d.β d.ν)
    (hG : d.G = (fieldPencil H E d.β d.ν)⁻¹) :
    ∀ x z, (((Rmat d * d.G)ᴴ * (Rmat d * d.G)) x z).im = 0 := by
  set A := fieldPencil H E d.β d.ν with hA
  have hAG : A * d.G = 1 := by rw [hG]; exact mul_nonsing_inv _ hν.1
  have hsym : d.Gᵀ = d.G := dynGenR_G_symm hH.1 hH.2 d hν hG
  have hW := Ward.sub_conjTranspose hAG
  have hAA : Aᴴ - A = (2 * Complex.I) • diagonal fun z => ((d.β * d.y z : ℝ) : ℂ) := by
    rw [hA, fieldPencil, conjTranspose_sub, conjTranspose_sub, hH.1.eq, conjTranspose_smul,
      conjTranspose_smul, conjTranspose_one, diagonal_conjTranspose]
    ext x z
    by_cases hxz : x = z
    · subst hxz
      apply Complex.ext <;> simp [RespData.y, Complex.conj_ofReal]
      ring
    · simp [hxz]
  have hR : (Rmat d)ᴴ * Rmat d = diagonal fun z => ((d.β * d.y z : ℝ) : ℂ) := by
    rw [Rmat, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext z
    have hy : 0 ≤ d.β * d.y z := mul_nonneg hβ.le (hν.2.2 z).le
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hy]
  have hM : (Rmat d * d.G)ᴴ * (Rmat d * d.G) =
      d.Gᴴ * diagonal (fun z => ((d.β * d.y z : ℝ) : ℂ)) * d.G := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rmat d)ᴴ, hR,
      ← Matrix.mul_assoc]
  have h2 : d.G - d.Gᴴ = (2 * Complex.I) • ((Rmat d * d.G)ᴴ * (Rmat d * d.G)) := by
    rw [hW, hAA, hM, Matrix.mul_smul, Matrix.smul_mul]
  intro x z
  have h3 : (d.G - d.Gᴴ) x z = ((2 * Complex.I) • ((Rmat d * d.G)ᴴ * (Rmat d * d.G))) x z := by
    rw [h2]
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul] at h3
  have h4 : d.G z x = d.G x z := by rw [← transpose_apply d.G x z, hsym]
  rw [h4] at h3
  simpa [Complex.mul_re, conjTranspose_mul] using congrArg Complex.re h3

/-- The retained space of a patch `S` for (32.8) [growth:discard]: a measurable real orthogonal
projection `Π` on `S`, a function of `RG`, such that at every positive root the discarded part
`(P_S − Π)e_y` of each unit vector has `‖RG(P_S − Π)e_y‖² ≤ c²`, and `rank Π ≤ q` once
`s_{q+1}(RGP_S) ≤ c`. -/
theorem increment_retained_split (l : ℕ) [NeZero l] (S : Finset (Site l)) (c : ℝ) (hc : 0 ≤ c) :
    ∃ Pr : Matrix (Site l) (Site l) ℂ → Matrix (Site l) (Site l) ℝ, Measurable Pr ∧
      (∀ M, IsProjOn S (Pr M)) ∧
      ∀ (H : Matrix (Site l) (Site l) ℂ) (E : ℝ) (d : RespData l), RealSym H → 0 < d.β →
        IsPositiveRoot H E d.β d.ν → d.G = (fieldPencil H E d.β d.ν)⁻¹ →
        (∀ y, Rq d (realVec (discVec S (Pr (Rmat d * d.G)) y)) ≤ c ^ 2) ∧
        ∀ q : ℕ, sv (Rmat d * d.G * projOn S) q ≤ c → (Pr (Rmat d * d.G)).rank ≤ q := by
  obtain ⟨Pr, hm, h⟩ := resp_split l S c hc
  refine ⟨Pr, hm, fun M => (h M).1, fun H E d hH hβ hν hG => ?_⟩
  have hr := increment_gram_real hH d hβ hν hG
  exact ⟨((h _).2 hr).1, fun q hq => ((h _).2 hr).2 q hq⟩

/-- A discarded vector `(P_S − Π)e_y` vanishes off `S`. -/
theorem increment_discVec_supp {S : Finset (Site l)} {Pr : Matrix (Site l) (Site l) ℝ}
    (h : IsProjOn S Pr) (y x : Site l) (hx : x ∉ S) : discVec S Pr y x = 0 := by
  rw [discVec, ite_eq_right (fun h' : x = y ∧ y ∈ S => hx (h'.1 ▸ h'.2)), h.2.2 x y (Or.inl hx),
    sub_zero]

/-- A discarded vector `(P_S − Π)e_y` has norm at most one. -/
theorem increment_discVec_norm {S : Finset (Site l)} {Pr : Matrix (Site l) (Site l) ℝ}
    (h : IsProjOn S Pr) (y : Site l) : l2sq (realVec (discVec S Pr y)) ≤ 1 := by
  obtain ⟨hsym, hidem, hsupp⟩ := h
  set u : Site l → ℝ := discVec S Pr y with hu
  have hu1 : ∑ x, u x ^ 2 ≤ 1 := by
    have hPyy : ∑ x, Pr x y ^ 2 = Pr y y := by
      conv_rhs => rw [← hidem, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [sq]
      congr 1
      exact congrFun (congrFun hsym x) y ▸ rfl
    have h0 : 0 ≤ Pr y y := hPyy ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    by_cases hy : y ∈ S
    · have e : ∀ x, u x ^ 2 = (if x = y then 1 - 2 * Pr x y else 0) + Pr x y ^ 2 := by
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
  refine le_of_eq_of_le (Finset.sum_congr rfl fun x _ => ?_) hu1
  rw [realVec, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-! ### Across a restoration -/

/-- `|vᵀMv'| ≤ η` for `v, v'` of norm at most one supported in `U` and `‖MP_U‖ ≤ η`. -/
theorem increment_entry_le {M : Matrix (Site l) (Site l) ℂ} {U : Finset (Site l)} {η : ℝ}
    (hη : 0 ≤ η) (hM : OpNormLe (M * projOn U) η) {v v' : Site l → ℂ} (hv : l2sq v ≤ 1)
    (hv' : l2sq v' ≤ 1) (hvU' : ∀ x ∉ U, v' x = 0) : ‖v ⬝ᵥ (M *ᵥ v')‖ ≤ η := by
  have hP : projOn U *ᵥ v' = v' := by
    funext x
    rw [projOn, mulVec_diagonal]
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx, one_mul]
    · rw [ite_eq_right hx, zero_mul, hvU' x hx]
  have hw : ∑ a, ‖(M *ᵥ v') a‖ ^ 2 ≤ η ^ 2 := by
    have h := hM v'
    rw [← mulVec_mulVec, hP] at h
    exact h.trans (mul_le_of_le_one_right (sq_nonneg _) hv')
  have h1 : ‖v ⬝ᵥ (M *ᵥ v')‖ ≤ ∑ a, ‖v a‖ * ‖(M *ᵥ v') a‖ := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun a _ => norm_mul _ _
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun a => ‖v a‖) (fun a => ‖(M *ᵥ v') a‖)
  have h3 : Real.sqrt (∑ a, ‖v a‖ ^ 2) ≤ 1 := Real.sqrt_le_one.2 hv
  have h4 : Real.sqrt (∑ a, ‖(M *ᵥ v') a‖ ^ 2) ≤ η := by
    rw [Real.sqrt_le_left hη]
    exact hw
  refine h1.trans (h2.trans ?_)
  calc Real.sqrt (∑ a, ‖v a‖ ^ 2) * Real.sqrt (∑ a, ‖(M *ᵥ v') a‖ ^ 2) ≤ 1 * η :=
        mul_le_mul h3 h4 (Real.sqrt_nonneg _) zero_le_one
    _ = η := one_mul η

/-- `‖RGv‖²` across a restoration: for a real `v` of norm at most one supported in `U`,
`r⁺(v) ≤ r⁻(v) + η` when `‖(G⁺ − G⁻)P_U‖ ≤ η`, at two positive roots. -/
theorem increment_jump_R {Hm Hp : Matrix (Site l) (Site l) ℂ} {E : ℝ} {dm dp : RespData l}
    (hm : StatePt Hm E dm) (hp : StatePt Hp E dp) {U : Finset (Site l)} {η : ℝ} (hη : 0 ≤ η)
    (hJ : OpNormLe ((dp.G - dm.G) * projOn U) η) (v : Site l → ℝ)
    (hv : l2sq (realVec v) ≤ 1) (hvU : ∀ x ∉ U, v x = 0) :
    Rq dp (realVec v) ≤ Rq dm (realVec v) + η := by
  have hreal : star (realVec v) = realVec v :=
    dynGenR_star_real fun x => Complex.ofReal_im _
  have e1 := dynGenR_ward_data hp.1.1 dp hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2 (realVec v)
  have e2 := dynGenR_ward_data hm.1.1 dm hm.2.2.1 hm.2.2.2.1 hm.2.2.2.2 (realVec v)
  rw [hreal] at e1 e2
  have h := increment_entry_le hη hJ hv hv (fun x hx => by simp [realVec, hvU x hx])
  have e3 : realVec v ⬝ᵥ ((dp.G - dm.G) *ᵥ realVec v) =
      realVec v ⬝ᵥ (dp.G *ᵥ realVec v) - realVec v ⬝ᵥ (dm.G *ᵥ realVec v) := by
    rw [sub_mulVec, dotProduct_sub]
  rw [e3] at h
  have h4 := Complex.abs_im_le_norm (realVec v ⬝ᵥ (dp.G *ᵥ realVec v) -
    realVec v ⬝ᵥ (dm.G *ᵥ realVec v))
  rw [Complex.sub_im, ← e1, ← e2] at h4
  have := (abs_le.1 (h4.trans h)).2
  linarith

/-- `‖RGv‖⁴_{4,c} = 𝔪β Σ|(Gv)_a|⁴` at a state with `𝔪, β, y > 0`. -/
theorem increment_Fq_eq (d : RespData l) (hm : 0 < d.m) (hβ : 0 < d.β) (hy : ∀ a, 0 < d.y a)
    (ξ : Site l → ℂ) : Fq d ξ = d.m * d.β * ∑ a, ‖(d.G *ᵥ ξ) a‖ ^ 4 := by
  rw [Fq, fourthC, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have e : ((Rmat d * d.G) *ᵥ ξ) a = ((Real.sqrt (d.β * d.y a) : ℝ) : ℂ) * (d.G *ᵥ ξ) a := by
    rw [← mulVec_mulVec, Rmat, mulVec_diagonal]
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow]
  have h1 : Real.sqrt (d.β * d.y a) ^ 4 = (d.β * d.y a) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (mul_pos hβ (hy a)).le]
  rw [h1, RespData.mass, RespData.h]
  have := hy a
  field_simp

/-- `‖RGv‖⁴_{4,c}` across a restoration at the same `𝔪, β`: `f⁺ ≤ 8f⁻ + 8𝔪βη⁴`. -/
theorem increment_jump_F {dm dp : RespData l} (hm : 0 < dm.m) (hβ : 0 < dm.β)
    (hym : ∀ a, 0 < dm.y a) (hyp : ∀ a, 0 < dp.y a) (hmm : dp.m = dm.m) (hββ : dp.β = dm.β)
    {U : Finset (Site l)} {η : ℝ} (hJ : OpNormLe ((dp.G - dm.G) * projOn U) η)
    (v : Site l → ℂ) (hv : l2sq v ≤ 1) (hvU : ∀ x ∉ U, v x = 0) :
    Fq dp v ≤ 8 * Fq dm v + 8 * (dm.m * dm.β) * η ^ 4 := by
  rw [increment_Fq_eq dp (hmm ▸ hm) (hββ ▸ hβ) hyp, increment_Fq_eq dm hm hβ hym, hmm, hββ]
  have hP : projOn U *ᵥ v = v := by
    funext x
    rw [projOn, mulVec_diagonal]
    by_cases hx : x ∈ U
    · rw [ite_eq_left hx, one_mul]
    · rw [ite_eq_right hx, zero_mul, hvU x hx]
  set δ := (dp.G - dm.G) *ᵥ v with hδ
  have hδ2 : ∑ a, ‖δ a‖ ^ 2 ≤ η ^ 2 := by
    have h := hJ v
    rw [← mulVec_mulVec, hP] at h
    exact h.trans (mul_le_of_le_one_right (sq_nonneg _) hv)
  have hδ4 : ∑ a, ‖δ a‖ ^ 4 ≤ η ^ 4 := by
    have h1 : ∑ a, ‖δ a‖ ^ 4 ≤ (∑ a, ‖δ a‖ ^ 2) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ =>
        Finset.single_le_sum (f := fun b => ‖δ a‖ ^ 2 * ‖δ b‖ ^ 2)
          (fun _ _ => by positivity) (Finset.mem_univ a))
      exact Finset.sum_congr rfl fun a _ => by ring
    refine h1.trans ?_
    have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) => sq_nonneg ‖δ a‖
    calc (∑ a, ‖δ a‖ ^ 2) ^ 2 ≤ (η ^ 2) ^ 2 := pow_le_pow_left₀ this hδ2 2
      _ = η ^ 4 := by ring
  have hsplit : ∀ a, (dp.G *ᵥ v) a = (dm.G *ᵥ v) a + δ a := fun a => by
    rw [hδ, sub_mulVec, Pi.sub_apply]
    ring
  have h4 : ∀ a, ‖(dp.G *ᵥ v) a‖ ^ 4 ≤ 8 * ‖(dm.G *ᵥ v) a‖ ^ 4 + 8 * ‖δ a‖ ^ 4 := fun a => by
    rw [hsplit a]
    have h1 := norm_add_le ((dm.G *ᵥ v) a) (δ a)
    have h2 : ‖(dm.G *ᵥ v) a + δ a‖ ^ 4 ≤ (‖(dm.G *ᵥ v) a‖ + ‖δ a‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 4
    refine h2.trans ?_
    have hx := norm_nonneg ((dm.G *ᵥ v) a)
    have hy := norm_nonneg (δ a)
    nlinarith [sq_nonneg (‖(dm.G *ᵥ v) a‖ - ‖δ a‖), sq_nonneg (‖(dm.G *ᵥ v) a‖ + ‖δ a‖),
      mul_nonneg hx hy, sq_nonneg (‖(dm.G *ᵥ v) a‖ ^ 2 - ‖δ a‖ ^ 2)]
  have hS : ∑ a, ‖(dp.G *ᵥ v) a‖ ^ 4 ≤ 8 * (∑ a, ‖(dm.G *ᵥ v) a‖ ^ 4) + 8 * η ^ 4 := by
    refine (Finset.sum_le_sum fun a _ => h4 a).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hmβ : 0 ≤ dm.m * dm.β := (mul_pos hm hβ).le
  calc dm.m * dm.β * ∑ a, ‖(dp.G *ᵥ v) a‖ ^ 4
      ≤ dm.m * dm.β * (8 * (∑ a, ‖(dm.G *ᵥ v) a‖ ^ 4) + 8 * η ^ 4) :=
        mul_le_mul_of_nonneg_left hS hmβ
    _ = 8 * (dm.m * dm.β * ∑ a, ‖(dm.G *ᵥ v) a‖ ^ 4) + 8 * (dm.m * dm.β) * η ^ 4 := by ring

/-! ### The splitting of an increment -/

/-- The weighted compression is additive. -/
theorem increment_weightA_add {N : ℕ} (w : Fin N → ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    weightA w (A + B) = weightA w A + weightA w B := by
  rw [weightA, weightA, weightA, Matrix.mul_add, Matrix.add_mul]

/-- The weighted compression is subtractive. -/
theorem increment_weightA_sub {N : ℕ} (w : Fin N → ℝ) (A B : Matrix (Fin N) (Fin N) ℂ) :
    weightA w (A - B) = weightA w A - weightA w B := by
  rw [weightA, weightA, weightA, Matrix.mul_sub, Matrix.sub_mul]

/-- The splitting of an increment `Δ` compressed to an enumeration `e` of sites of `F` (§32):
with `Π` the sum of the projections `Π_k` (rank at most `q`) of the `m` parts `F_k` of a cover
of `F`, and `v_x = (P_{F_k} − Π_k)e_x` for `x ∈ F_k`,
`WΔ_FW = W(ΠΔP_F + (P_F − Π)ΔΠ)W + W(P_F − Π)Δ(P_F − Π)W`. The first term has rank at most
`2mq`; the entries of the second are `√(w_i w_j) v_xᵀΔv_z`. -/
theorem increment_decomp {N : ℕ} (Δ : Matrix (Site l) (Site l) ℂ) (F : Finset (Site l))
    (pt : Site l → ℕ) (m q : ℕ) (Pr : ℕ → Matrix (Site l) (Site l) ℝ)
    (hpt : ∀ x ∈ F, pt x < m) (hPr : ∀ k, IsProjOn (F.filter fun y => pt y = k) (Pr k))
    (hrk : ∀ k < m, (Pr k).rank ≤ q) (e : Fin N → Site l) (he : ∀ i, e i ∈ F)
    (w' : Fin N → ℝ) (Wm η : ℝ) (hw : ∀ i, 0 ≤ w' i ∧ w' i ≤ Wm)
    (hη : ∀ x ∈ F, ∀ z ∈ F,
      ‖realVec (discVec (F.filter fun y => pt y = pt x) (Pr (pt x)) x) ⬝ᵥ
        (Δ *ᵥ realVec (discVec (F.filter fun y => pt y = pt z) (Pr (pt z)) z))‖ ≤ η) :
    ∃ L E : Matrix (Fin N) (Fin N) ℂ, weightA w' (Δ.submatrix e e) = L + E ∧
      L.rank ≤ 2 * m * q ∧ ‖E‖ ≤ 4 * N * Wm * η := by
  classical
  set Pc : Fin m → Matrix (Site l) (Site l) ℂ := fun k => (Pr k).map (fun t => (t : ℂ)) with hPc
  set Pic : Matrix (Site l) (Site l) ℂ := ∑ k, Pc k with hPi
  set PF : Matrix (Site l) (Site l) ℂ := projOn F with hPF
  set Q : Matrix (Site l) (Site l) ℂ := PF - Pic with hQ
  have hfac : ∀ k : Fin m, ∃ X : Matrix (Site l) (Fin (Pr k).rank) ℝ,
      ∃ Y : Matrix (Fin (Pr k).rank) (Site l) ℝ, Pr k = X * Y := fun k =>
    increment_rank_factor _
  choose X Y hXY using hfac
  set Xb : Matrix (Site l) (Σ k : Fin m, Fin (Pr k).rank) ℂ :=
    of fun a p => ((X p.1 a p.2 : ℝ) : ℂ) with hXb
  set Yb : Matrix (Σ k : Fin m, Fin (Pr k).rank) (Site l) ℂ :=
    of fun p b => ((Y p.1 p.2 b : ℝ) : ℂ) with hYb
  have hPiXY : Pic = Xb * Yb := by
    ext a b
    rw [Matrix.mul_apply, Fintype.sum_sigma, hPi, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [hPc, map_apply]
    have h1 : Pr k a b = (X k * Y k) a b := by rw [← hXY k]
    rw [h1, Matrix.mul_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.ofReal_mul]
    rfl
  -- the columns of `Q`
  have hcol : ∀ z ∈ F, ∀ a, Q a z =
      realVec (discVec (F.filter fun y => pt y = pt z) (Pr (pt z)) z) a := by
    intro z hz a
    have hk : pt z < m := hpt z hz
    have hPia : Pic a z = ((Pr (pt z) a z : ℝ) : ℂ) := by
      rw [hPi, Matrix.sum_apply, Finset.sum_eq_single (⟨pt z, hk⟩ : Fin m)]
      · simp only [hPc, map_apply]
      · intro k _ hne
        simp only [hPc, map_apply]
        rw [(hPr k).2.2 a z (Or.inr ?_), Complex.ofReal_zero]
        rw [Finset.mem_filter]
        rintro ⟨-, h⟩
        exact hne (Fin.ext h.symm)
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hzF : z ∈ F.filter fun y => pt y = pt z := Finset.mem_filter.2 ⟨hz, rfl⟩
    rw [hQ, Matrix.sub_apply, hPia, hPF, projOn, diagonal_apply, realVec, discVec]
    by_cases haz : a = z
    · subst haz
      simp [hz, hzF]
    · simp [haz]
  have hQsym : ∀ x a, Q x a = Q a x := by
    intro x a
    rw [hQ, Matrix.sub_apply, Matrix.sub_apply, hPF, projOn, diagonal_apply, diagonal_apply, hPi,
      Matrix.sum_apply, Matrix.sum_apply]
    congr 1
    · by_cases h : x = a
      · subst h; rfl
      · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [hPc, map_apply]
      rw [← transpose_apply (Pr k) a x, (hPr k).1]
  have hQQ : ∀ x ∈ F, ∀ z ∈ F, (Q * Δ * Q) x z =
      realVec (discVec (F.filter fun y => pt y = pt x) (Pr (pt x)) x) ⬝ᵥ
        (Δ *ᵥ realVec (discVec (F.filter fun y => pt y = pt z) (Pr (pt z)) z)) := by
    intro x hx z hz
    rw [Matrix.mul_assoc, Matrix.mul_apply']
    congr 1
    · funext a
      rw [hQsym, hcol x hx a]
    · funext a
      rw [Matrix.mul_apply', mulVec, dotProduct]
      congr 1
      funext b
      rw [hcol z hz b]
  -- the compression
  have hsubm : Δ.submatrix e e = (PF * Δ * PF).submatrix e e := by
    ext i j
    rw [submatrix_apply, submatrix_apply, hPF, projOn, mul_diagonal, diagonal_mul,
      ite_eq_left (he i), ite_eq_left (he j), one_mul, mul_one]
  have hsplit : PF * Δ * PF = (Pic * Δ * PF + Q * Δ * Pic) + Q * Δ * Q := by
    rw [hQ]
    noncomm_ring
  set Z1 : Matrix (Site l) ((Σ k : Fin m, Fin (Pr k).rank) ⊕ (Σ k : Fin m, Fin (Pr k).rank)) ℂ :=
    fromCols Xb (Q * Δ * Xb) with hZ1
  set Z2 : Matrix ((Σ k : Fin m, Fin (Pr k).rank) ⊕ (Σ k : Fin m, Fin (Pr k).rank)) (Site l) ℂ :=
    fromRows (Yb * Δ * PF) Yb with hZ2
  have hZ : Pic * Δ * PF + Q * Δ * Pic = Z1 * Z2 := by
    rw [hZ1, hZ2, fromCols_mul_fromRows, hPiXY]
    simp only [Matrix.mul_assoc]
  refine ⟨weightA w' ((Pic * Δ * PF + Q * Δ * Pic).submatrix e e),
    weightA w' ((Q * Δ * Q).submatrix e e), ?_, ?_, ?_⟩
  · have hadd : ∀ A B : Matrix (Site l) (Site l) ℂ,
        (A + B).submatrix e e = A.submatrix e e + B.submatrix e e := fun _ _ => rfl
    rw [hsubm, hsplit, hadd, increment_weightA_add]
  · have hW : weightA w' ((Z1 * Z2).submatrix e e) =
        (rdiag (fun i => √(w' i)) * Z1.submatrix e id) *
          (Z2.submatrix id e * rdiag (fun i => √(w' i))) := by
      rw [weightA, submatrix_mul _ _ e id e Function.bijective_id]
      simp only [Matrix.mul_assoc]
    rw [hZ, hW]
    refine (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans ?_)
    rw [Fintype.card_sum, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    have h1 : ∑ k : Fin m, (Pr k).rank ≤ ∑ _k : Fin m, q :=
      Finset.sum_le_sum fun k _ => hrk k k.isLt
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    linarith
  · have h := weightA_norm_le ((Q * Δ * Q).submatrix e e) w' (fun _ => 1) Wm η hw
      (fun i j => by rw [submatrix_apply, hQQ _ (he i) _ (he j)]; exact hη _ (he i) _ (he j))
      (fun _ => by simp)
    rwa [diagonal_one, Matrix.one_mul] at h

end Anderson2D.Growth
