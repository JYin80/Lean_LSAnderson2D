module

public import Anderson2D.Stage.ScalarNode

/-!
# The ordinary condition at a node of a stage of the `ℰ`-process

The consequences of the scalar ordinary condition at a node of stage `j` that the telescoping
along the run and the node success take: the positive root, the inverse bound `4/3`, the field
cap, the lower bound of the Laplacian by `Π₀`, and `‖Q‖ ≤ 1/4`; and the gap of the reference
form `𝓛̄_s` of (13.1).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### The projection `Π₀` of §13.1 -/

private theorem sord_card_ne : (Fintype.card (Site l) : ℝ) ≠ 0 := by
  simp [Fintype.card_prod, ZMod.card, NeZero.ne l]

private theorem sord_PP : (constProj : Matrix (Site l) (Site l) ℝ) * constProj = constProj := by
  have hN := sord_card_ne (l := l)
  ext a b
  simp only [constProj, Matrix.mul_apply, of_apply, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

private theorem sord_PT : (constProj : Matrix (Site l) (Site l) ℝ)ᵀ = constProj := by
  ext a b; rfl

private theorem sord_offT : (offConst : Matrix (Site l) (Site l) ℝ)ᵀ = offConst := by
  rw [offConst, transpose_sub, transpose_one, sord_PT]

private theorem sord_offP : (offConst : Matrix (Site l) (Site l) ℝ) * constProj = 0 := by
  rw [offConst, Matrix.sub_mul, Matrix.one_mul, sord_PP, sub_self]

private theorem sord_Poff : (constProj : Matrix (Site l) (Site l) ℝ) * offConst = 0 := by
  rw [offConst, Matrix.mul_sub, Matrix.mul_one, sord_PP, sub_self]

private theorem sord_offoff : (offConst : Matrix (Site l) (Site l) ℝ) * offConst = offConst := by
  rw [offConst, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, sord_PP]
  abel

/-- For a symmetric `A`, `(Af)·v = f·(Av)`. -/
private theorem sord_dot_symm {A : Matrix (Site l) (Site l) ℝ} (hA : Aᵀ = A)
    (f v : Site l → ℝ) : (A *ᵥ f) ⬝ᵥ v = f ⬝ᵥ (A *ᵥ v) := by
  conv_lhs => rw [← hA, ← vecMul_transpose, transpose_transpose]
  rw [← dotProduct_mulVec]

/-- `f·Π₀f = ‖Π₀f‖²`. -/
private theorem sord_off_sq (f : Site l → ℝ) :
    f ⬝ᵥ (offConst *ᵥ f) = (offConst *ᵥ f) ⬝ᵥ (offConst *ᵥ f) := by
  rw [sord_dot_symm sord_offT, mulVec_mulVec, sord_offoff]

/-- `Π₀ ≽ 0`. -/
private theorem sord_off_nonneg (f : Site l → ℝ) : 0 ≤ f ⬝ᵥ (offConst *ᵥ f) := by
  rw [sord_off_sq]
  exact Finset.sum_nonneg fun x _ => mul_self_nonneg _

/-- `f·((c • A)f) = c (f·Af)`. -/
private theorem sord_dot_smul (c : ℝ) (A : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ) :
    f ⬝ᵥ ((c • A) *ᵥ f) = c * (f ⬝ᵥ (A *ᵥ f)) := by
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]

/-- `offConstInv (W Π₀) = W⁻¹ Π₀` for `W ≠ 0`. -/
private theorem sord_offConstInv_smul {W : ℝ} (hW : W ≠ 0) :
    offConstInv (W • (offConst : Matrix (Site l) (Site l) ℝ)) = W⁻¹ • offConst := by
  have h : (W • (offConst : Matrix (Site l) (Site l) ℝ) + constProj) *
      (W⁻¹ • offConst + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.mul_smul, sord_offoff, sord_offP, sord_Poff, sord_PP, smul_smul,
      mul_inv_cancel₀ hW, one_smul, smul_zero, smul_zero, add_zero, zero_add, offConst,
      sub_add_cancel]
  rw [offConstInv, Matrix.inv_eq_right_inv h, add_sub_cancel_right]

/-- The gap of the reference form: if `U₀ ≼ W₀`, then `𝓛̄_s ≽ (W₀ + c₀⁻¹(e^s − 1))⁻¹ Π₀`. -/
theorem refL_gap (𝔪 E : ℝ) (m : ℂ) (cg Cg W₀ s : ℝ) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg)
    (hW₀ : 0 < W₀) (hs : 0 ≤ s) :
    let d₀ := clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
    let c₀ := d₀.β / d₀.m
    LoewnerLe (refU d₀.Lap c₀ 0) (W₀ • (1 : Matrix (Site l) (Site l) ℝ)) →
    LoewnerLe ((W₀ + c₀⁻¹ * (Real.exp s - 1))⁻¹ • offConst) (refL d₀.Lap c₀ s) := by
  intro d₀ c₀ hU
  obtain ⟨h0T, -, h0P, -⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap 0 le_rfl
  obtain ⟨hsT, hs0, hsP, hsdet⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap s hs
  have hc₀ : 0 < c₀ := by
    change 0 < (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
      (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m
    simp only [clData, remVar]
    positivity
  have he : 0 ≤ Real.exp s - 1 := by linarith [Real.one_le_exp hs]
  set a := c₀⁻¹ * (Real.exp s - 1) with ha
  have ha0 : 0 ≤ a := mul_nonneg (inv_pos.2 hc₀).le he
  set W := W₀ + a with hWdef
  have hW : 0 < W := by linarith
  set U₀ := refU d₀.Lap c₀ 0 with hU₀
  set U := refU d₀.Lap c₀ s with hUdef
  -- `U_s = U₀ + c₀⁻¹(e^s − 1) Π₀`
  have hUs : U = U₀ + a • offConst := by
    simp only [hUdef, hU₀, refU, Real.exp_zero, sub_self, mul_zero, zero_smul, add_zero, ha]
  -- `U₀ ≼ W₀ Π₀`, since `U₀` is symmetric and kills constants
  have hU₀off : LoewnerLe U₀ (W₀ • offConst) := by
    intro f
    set g := offConst *ᵥ f with hg
    have hPf : U₀ *ᵥ f = U₀ *ᵥ g := by
      rw [hg, mulVec_mulVec, offConst, Matrix.mul_sub, Matrix.mul_one, h0P, sub_zero]
    have h1 : f ⬝ᵥ (U₀ *ᵥ f) = g ⬝ᵥ (U₀ *ᵥ g) := by
      rw [hPf, ← sord_dot_symm h0T, hPf, sord_dot_symm h0T]
    have h2 := hU g
    rw [sord_dot_smul, one_mulVec] at h2
    rw [h1, sord_dot_smul, sord_off_sq]
    exact h2
  have hUB : LoewnerLe U (W • offConst) := by
    intro f
    have h1 := hU₀off f
    rw [sord_dot_smul] at h1
    rw [hUs, add_mulVec, dotProduct_add, sord_dot_smul, sord_dot_smul, hWdef]
    linarith
  have hBT : (W • (offConst : Matrix (Site l) (Site l) ℝ))ᵀ = W • offConst := by
    rw [transpose_smul, sord_offT]
  have hBP : (W • (offConst : Matrix (Site l) (Site l) ℝ)) * constProj = 0 := by
    rw [Matrix.smul_mul, sord_offP, smul_zero]
  have h := loewner_offConstInv_anti hsT hBT hs0 hsP hBP hsdet hUB
  rw [sord_offConstInv_smul hW.ne'] at h
  exact h

/-! ### The Neumann bound `‖Q‖ ≤ 1/4 ⇒ ‖(I − Q)⁻¹‖ ≤ 4/3` -/

section L2

open scoped Matrix.Norms.L2Operator

local notation "l2n " v:max => ‖(WithLp.toLp 2 v : EuclideanSpace ℂ _)‖

attribute [local instance 2000] rootBranch_matModule

private theorem sord_l2_sq (v : Site l → ℂ) : (l2n v) ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

private theorem sord_mulVec_le (A : Matrix (Site l) (Site l) ℂ) (v : Site l → ℂ) :
    l2n (A *ᵥ v) ≤ ‖A‖ * l2n v := by
  simpa using Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 v)

private theorem sord_opNormLe_of_norm {A : Matrix (Site l) (Site l) ℂ} {c : ℝ}
    (h : ‖A‖ ≤ c) : OpNormLe A c := by
  intro v
  have h1 : l2n (A *ᵥ v) ≤ c * l2n v :=
    (sord_mulVec_le A v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  rw [← sord_l2_sq, ← sord_l2_sq]
  calc (l2n (A *ᵥ v)) ^ 2 ≤ (c * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = c ^ 2 * (l2n v) ^ 2 := by ring

private theorem sord_norm_of_opNormLe {A : Matrix (Site l) (Site l) ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : OpNormLe A c) : ‖A‖ ≤ c := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have h1 := h x.ofLp
  have e1 : Matrix.toEuclideanCLM (n := Site l) (𝕜 := ℂ) A x = WithLp.toLp 2 (A *ᵥ x.ofLp) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  have e2 : (WithLp.toLp 2 x.ofLp : EuclideanSpace ℂ (Site l)) = x := rfl
  rw [← sord_l2_sq, ← sord_l2_sq, e2] at h1
  rw [e1]
  have h2 : (l2n (A *ᵥ x.ofLp)) ^ 2 ≤ (c * ‖x‖) ^ 2 := by rw [mul_pow]; exact h1
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)) two_ne_zero).mp h2

/-- If `K G = 1` and `a ‖v‖ ≤ ‖K v‖` for all `v`, then `‖G‖ ≤ 1/a`. -/
private theorem sord_inv_norm {K G : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hKG : K * G = 1) (hlow : ∀ v, a * l2n v ≤ l2n (K *ᵥ v)) : ‖G‖ ≤ 1 / a := by
  refine sord_norm_of_opNormLe (by positivity) fun v => ?_
  have h1 := hlow (G *ᵥ v)
  rw [mulVec_mulVec, hKG, one_mulVec] at h1
  have h2 : l2n (G *ᵥ v) ≤ 1 / a * l2n v := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ ha]
    linarith
  rw [← sord_l2_sq, ← sord_l2_sq]
  calc (l2n (G *ᵥ v)) ^ 2 ≤ (1 / a * l2n v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = (1 / a) ^ 2 * (l2n v) ^ 2 := by ring

/-- A lower bound `a ‖v‖ ≤ ‖M v‖` with `a > 0` makes `M` invertible. -/
private theorem sord_det_of_low {M : Matrix (Site l) (Site l) ℂ} {a : ℝ} (ha : 0 < a)
    (hlow : ∀ v, a * l2n v ≤ l2n (M *ᵥ v)) : IsUnit M.det := by
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  have h1 := hlow v
  rw [hv] at h1
  have h2 : l2n v = 0 := by
    have : a * l2n v ≤ 0 := by simpa using h1
    have hn := norm_nonneg (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
    nlinarith
  apply hv0
  have := (norm_eq_zero.mp h2)
  simpa using congrArg WithLp.ofLp this

/-- An operator bound `‖Q‖ ≤ 1/4` makes `I − Q` invertible with `‖(I − Q)⁻¹‖ ≤ 4/3`. -/
private theorem sord_invCap {Q : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q (1 / 4)) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ (4 / 3) := by
  have hlow : ∀ v, (3 / 4 : ℝ) * l2n v ≤ l2n ((1 - Q) *ᵥ v) := by
    intro v
    have h1 : l2n (Q *ᵥ v) ≤ 1 / 4 * l2n v := by
      have h2 : (l2n (Q *ᵥ v)) ^ 2 ≤ (1 / 4 * l2n v) ^ 2 := by
        rw [sord_l2_sq, mul_pow, sord_l2_sq]
        exact hQ v
      exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2
    have h3 := norm_sub_norm_le (WithLp.toLp 2 v : EuclideanSpace ℂ (Site l))
      (WithLp.toLp 2 (Q *ᵥ v))
    rw [← WithLp.toLp_sub] at h3
    rw [sub_mulVec, one_mulVec]
    linarith
  have hdet := sord_det_of_low (by norm_num : (0 : ℝ) < 3 / 4) hlow
  refine ⟨hdet, sord_opNormLe_of_norm ?_⟩
  have := sord_inv_norm (by norm_num : (0 : ℝ) < 3 / 4) (mul_nonsing_inv _ hdet) hlow
  rwa [one_div_div] at this

end L2

/-- A positive solution at the scaled state `baseData H₀ E γ Y p ν` with `Y > 0` comes from a
positive root `ν` of (4.2) for `H₀ + diag Z`. -/
private theorem sord_unscale {H0 : Matrix (Site l) (Site l) ℂ} {E γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (h : RootState (baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, H, E', -, hν, hG⟩ := h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  have hGd : (baseData H0 E γ Y p ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hunit : IsUnit P.det := by
    by_contra hn
    have hz : (baseData H0 E γ Y p ν).G = 0 := by
      rw [hGd, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
    have hGu : IsUnit (baseData H0 E γ Y p ν).G.det := by
      rw [hG]
      exact Matrix.isUnit_nonsing_inv_det _ hν.1
    rw [hz] at hGu
    simp at hGu
  refine ⟨hunit, fun x => ?_, fun x => ?_⟩
  · have h1 := hν.2.1 x
    rw [← hG, hGd] at h1
    change ν x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • P⁻¹) x x at h1
    rw [Matrix.smul_apply, smul_eq_mul, div_eq_iff hY0] at h1
    rw [h1]
    push_cast
    field_simp
    rfl
  · have h1 := hν.2.2 x
    change 0 < (ν x / (Y : ℂ)).im at h1
    rw [Complex.div_ofReal_im] at h1
    exact (div_pos_iff_of_pos_right hY).mp h1

omit [NeZero l] in
/-- The analytic matrix is invariant under the scaling `(G, β) ↦ (Y⁻¹G, Y²β)` of the state. -/
private theorem sord_analyticQ_scale {Y : ℝ} (hY : Y ≠ 0) (G : Matrix (Site l) (Site l) ℂ)
    (β : ℝ) : analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- `OpNormLe` is monotone in the bound. -/
private theorem sord_opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s)
    (hst : s ≤ t) (h : OpNormLe M s) : OpNormLe M t := by
  intro x
  refine (h x).trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => by positivity))
  exact pow_le_pow_left₀ hs hst 2

section Ord

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The ordinary condition at a node `k_j ≤ i < k_{j+1}` with `Δ ≤ 1/2` gives the node premises
of the telescoping along the run (with `C₀ = 4/3`) and the analytic bound of node success. -/
theorem stageRun_ordNode (E 𝔪 𝔟 ρ CP Bs C ϑ V W : ℝ) (m : ℂ) (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) (hji : k j ≤ i) (hij : i < k (j + 1))
    (hΔ : C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2)
    (hx : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4)
    (hcapV : ‖m‖ + m.im / 2 + 2 / m.im ≤ V)
    (hW : 0 < W) (hWV : 2 * W ≤ V)
    (hgap : LoewnerLe (W⁻¹ • offConst)
      (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) (gridTime g i)))
    (hord : stageOrdE E 𝔪 𝔟 ρ CP Bs C ϑ m g ℰ k ω i) :
    let γ := 1 / 𝔪
    let H0 := stageBaseE m.im ℰ ω (j + 1)
    let ν : ℕ → Site l → ℂ := fun i => (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).getD 0
    let p : ℕ → (Site l → ℝ) × ℝ := fun i => (gridX g γ i ω, gridTime g i)
    (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).isSome ∧
      IsPositiveRoot (respHam' H0 (p i).1) E (remVar γ (p i).2) (ν i) ∧
      InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) (4 / 3) ∧
      FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) V ∧
      (∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
        f ⬝ᵥ ((baseData H0 E γ m.im (p i) (ν i)).Lap *ᵥ f)) ∧
      OpNormLe (analyticQ (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).G
        (stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i).β) (1 / 4) := by
  intro γ H0 ν p
  have hγ : 0 < γ := one_div_pos.2 h𝔪
  obtain ⟨hsome, hfield, hlow, -, hQ, -⟩ := hord
  set d := stageRunDataE E 𝔪 𝔟 ρ m g ℰ k ω j i with hd
  have hdE : d = stageDataE E 𝔪 𝔟 ρ m g ℰ k ω i :=
    stageRunDataE_eq_data E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij
  rw [← hdE] at hfield hlow hQ
  set Y := m.im with hYdef
  set Δ := C * Y ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) with hΔdef
  have hdb : d = baseData H0 E γ Y (p i) (ν i) := rfl
  have hR := stageRunE_eq_root E 𝔪 𝔟 ρ m g ℰ k hk ω j i hji hij
  have hsome' : (stageRunE E 𝔪 𝔟 ρ m g ℰ k ω j i).isSome := by rw [hR]; exact hsome
  -- the analytic bound `‖Q‖ ≤ 1/4`
  have hx0 : 0 ≤ 𝔟 ^ (-(dExp / 10000)) := (Real.rpow_pos_of_pos (by linarith) _).le
  have hQ4 : OpNormLe (analyticQ d.G d.β) (1 / 4) := sord_opNormLe_mono hx0 hx hQ
  -- the positive root
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hRS : RootState d := by
    have hR1 : stageRoot E 𝔪 𝔟 ρ m g (oneCell ℰ) k ω i = stageRootE E 𝔪 𝔟 ρ m g ℰ k ω i := by
      rw [stageRoot_eq_E, hE]
    have h1 := (stage_rootState E 𝔪 𝔟 ρ m g (oneCell ℰ) k hk h𝔪 hY h𝔟 ω).2 i
      ((hk.monotone (Nat.zero_le j)).trans hji) (by rw [hR1]; exact hsome)
    rw [← stageDataE_oneCell E 𝔪 𝔟 ρ m g ℰ k hs ω i, ← hdE] at h1
    exact h1
  have hroot : IsPositiveRoot (respHam' H0 (p i).1) E (remVar γ (p i).2) (ν i) := by
    rw [hdb] at hRS
    exact sord_unscale hY hRS
  -- the inverse bound `4/3`
  set P := fieldPencil (respHam' H0 (p i).1) E (remVar γ (p i).2) (ν i) with hP
  have hQ' : OpNormLe (analyticQ P⁻¹ (remVar γ (p i).2)) (1 / 4) := by
    have h1 : d.G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
    have h2 : d.β = Y ^ 2 * remVar γ (p i).2 := rfl
    rw [h1, h2, sord_analyticQ_scale hY.ne'] at hQ4
    exact hQ4
  obtain ⟨hdet, hop⟩ := sord_invCap hQ'
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) (4 / 3) := by
    refine (invBound_iff_opNormLe _ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h, branchData', remVar]
      positivity
    · intro x
      exact hroot.2.2 x
  -- the field cap
  have hΔ' : Δ ≤ 1 / 2 := hΔ
  have hcap : FieldCap (branchData' H0 (1 / γ) E γ (fun _ => ν i) (p i)) V := by
    intro x
    change ‖ν i x‖ + 1 / (ν i x).im ≤ V
    have h1 : ‖ν i x / (Y : ℂ) - m / (Y : ℂ)‖ ≤ Δ := hfield x
    have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h2 : ‖ν i x - m‖ ≤ Y / 2 := by nlinarith
    have h3 : ‖ν i x‖ ≤ ‖m‖ + Y / 2 := by
      have := norm_le_norm_add_norm_sub' (ν i x) m
      linarith
    have h4 : Y / 2 ≤ (ν i x).im := by
      have h5 : |(ν i x - m).im| ≤ ‖ν i x - m‖ := Complex.abs_im_le_norm _
      rw [Complex.sub_im] at h5
      have := (abs_le.1 h5).1
      linarith
    have h6 : 1 / (ν i x).im ≤ 2 / Y := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    linarith
  -- the lower bound of the Laplacian
  have hLap : ∀ f : Site l → ℝ, V⁻¹ * (f ⬝ᵥ (offConst *ᵥ f)) ≤
      f ⬝ᵥ ((baseData H0 E γ m.im (p i) (ν i)).Lap *ᵥ f) := by
    intro f
    rw [← hdb]
    have h1 := hlow f
    have h2 := hgap f
    rw [sord_dot_smul] at h1 h2
    have hq := sord_off_nonneg f
    set q := f ⬝ᵥ (offConst *ᵥ f)
    set r := f ⬝ᵥ (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) (gridTime g i) *ᵥ f)
    have hr : 0 ≤ r := le_trans (mul_nonneg (inv_pos.2 hW).le hq) h2
    have hV : 0 < V := by linarith
    have h3 : V⁻¹ * q ≤ (2 * W)⁻¹ * q :=
      mul_le_mul_of_nonneg_right (inv_anti₀ (by linarith) hWV) hq
    have h4 : (2 * W)⁻¹ * q = 1 / 2 * (W⁻¹ * q) := by rw [mul_inv]; ring
    have h5 : 1 / 2 * r ≤ (1 - Δ) * r := mul_le_mul_of_nonneg_right (by linarith) hr
    linarith
  exact ⟨hsome', hroot, hinv, hcap, hLap, hQ4⟩

end Ord

end Anderson2D.Stage
