module

public import Anderson2D.Stage.PropAssemblyPath
public import Anderson2D.Stage.StartDecay
public import Anderson2D.Stage.StartCentral
public import Anderson2D.Stage.StartJoin
public import Anderson2D.Stage.RowExpStart
public import Anderson2D.Stage.CellsJoin

/-!
# The first join of Proposition 8

The base of the induction along the joins of Proposition 8 [wa:prop] at the central frame: the
stopped bundle of §14 before the first join, the outputs of Proposition 9 [co:jump] at the first
join, and (14.2) [wa:ordinary] with the first line of (14.3) [wa:spatial] after it, for every
history of the start event.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Norms under a change of the masses -/

section Norms

variable {c c' : Site l → ℝ}

/-- A weighted counting norm is nonnegative. -/
private theorem psj_wNorm_nonneg (hc : ∀ x, 0 < c x) (p : ℝ) (v : Site l → ℂ) :
    0 ≤ wNorm p c v :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (Real.rpow_nonneg (hc x).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _

/-- A field norm is nonnegative. -/
private theorem psj_field_nonneg (hc : ∀ x, 0 < c x) (p : ℝ) (f : Site l → ℝ) :
    0 ≤ fieldNorm p c f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hc x).le (Real.rpow_nonneg (abs_nonneg _) _)) _

/-- A mixed bound at a larger constant. -/
private theorem psj_mix_mono (hc : ∀ x, 0 < c x) {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (hst : s ≤ t) (h : MixLe c M s) : MixLe c M t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right hst (psj_wNorm_nonneg hc _ _))

/-- The sum of two mixed bounds. -/
private theorem psj_mix_add (hc : ∀ x, 0 < c x) {M M' : Matrix (Site l) (Site l) ℂ} {s t : ℝ}
    (h : MixLe c M s) (h' : MixLe c (M' - M) t) : MixLe c M' (s + t) := by
  have e : M' = M + (M' - M) := by abel
  rw [e]
  exact terminalCells_mix_add hc h h'

/-- The mixed norm changes by at most the factor `3/2` when the masses change by at most `2`. -/
private theorem psj_mix_mass (hc : ∀ x, 0 < c x) (hc' : ∀ x, 0 < c' x)
    (h2 : ∀ x, c x ≤ 2 * c' x ∧ c' x ≤ 2 * c x) {M : Matrix (Site l) (Site l) ℂ} {t : ℝ}
    (ht : 0 ≤ t) (h : MixLe c M t) : MixLe c' M (3 / 2 * t) := by
  have hq : ∀ {a b : ℝ}, 0 ≤ a → a ≤ 2 * b → a ^ (1 / 4 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) :=
    fun {a b} ha hab => by
      rw [← Real.mul_rpow (by norm_num) (by linarith)]
      exact Real.rpow_le_rpow ha hab (by norm_num)
  have h4 : ∀ v : Site l → ℂ, wNorm 4 c' v ≤ 2 ^ (1 / 4 : ℝ) * wNorm 4 c v := fun v => by
    unfold wNorm
    refine hq (Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hc' x).le _)
      (Real.rpow_nonneg (norm_nonneg _) _)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one,
      ← div_eq_mul_inv, le_div_iff₀ (hc x), inv_mul_le_iff₀ (hc' x)]
    linarith [(h2 x).1]
  have h43 : ∀ v : Site l → ℂ, wNorm (4 / 3) c v ≤ 2 ^ (1 / 4 : ℝ) * wNorm (4 / 3) c' v :=
    fun v => by
      have e : ∀ d : Site l → ℝ, wNorm (4 / 3) d v =
          (∑ x, d x ^ (1 / 3 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := fun d => by
        unfold wNorm
        norm_num
      rw [e, e]
      have h5 : ∑ x, c x ^ (1 / 3 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ) ≤
          2 ^ (1 / 3 : ℝ) * ∑ x, c' x ^ (1 / 3 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [← mul_assoc, ← Real.mul_rpow (by norm_num) (hc' x).le]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hc x).le (h2 x).1 (by norm_num))
          (Real.rpow_nonneg (norm_nonneg _) _)
      have hS : ∀ d : Site l → ℝ, (∀ x, 0 < d x) →
          0 ≤ ∑ x, d x ^ (1 / 3 : ℝ) * ‖v x‖ ^ (4 / 3 : ℝ) := fun d hd =>
        Finset.sum_nonneg fun x _ => mul_nonneg (Real.rpow_nonneg (hd x).le _)
          (Real.rpow_nonneg (norm_nonneg _) _)
      refine (Real.rpow_le_rpow (hS c hc) h5 (by norm_num)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (hS c' hc'), ← Real.rpow_mul (by norm_num)]
      norm_num
  have h6 : (2 : ℝ) ^ (1 / 4 : ℝ) * 2 ^ (1 / 4 : ℝ) ≤ 3 / 2 := by
    rw [← Real.rpow_add (by norm_num), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  intro v
  have h0 : (0 : ℝ) ≤ 2 ^ (1 / 4 : ℝ) := by positivity
  have h7 := psj_wNorm_nonneg hc' (4 / 3) v
  calc wNorm 4 c' (M *ᵥ v) ≤ 2 ^ (1 / 4 : ℝ) * wNorm 4 c (M *ᵥ v) := h4 _
    _ ≤ 2 ^ (1 / 4 : ℝ) * (t * (2 ^ (1 / 4 : ℝ) * wNorm (4 / 3) c' v)) :=
        mul_le_mul_of_nonneg_left ((h v).trans (mul_le_mul_of_nonneg_left (h43 v) ht)) h0
    _ = (2 ^ (1 / 4 : ℝ) * 2 ^ (1 / 4 : ℝ)) * (t * wNorm (4 / 3) c' v) := by ring
    _ ≤ 3 / 2 * (t * wNorm (4 / 3) c' v) := mul_le_mul_of_nonneg_right h6 (mul_nonneg ht h7)
    _ = _ := by ring

/-- `‖f‖_{L²}` changes by at most the factor `3/2` when the masses change by at most `2`. -/
private theorem psj_field_two (hc : ∀ x, 0 < c x) (h : ∀ x, c x ≤ 2 * c' x) (f : Site l → ℝ) :
    fieldNorm 2 c f ≤ 3 / 2 * fieldNorm 2 c' f := by
  have hc' : ∀ x, 0 < c' x := fun x => by linarith [h x, hc x]
  have hS : 0 ≤ ∑ x, c' x * |f x| ^ (2 : ℝ) := Finset.sum_nonneg fun x _ =>
    mul_nonneg (hc' x).le (Real.rpow_nonneg (abs_nonneg _) _)
  have h1 : ∑ x, c x * |f x| ^ (2 : ℝ) ≤ 2 * ∑ x, c' x * |f x| ^ (2 : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h x) (Real.rpow_nonneg (abs_nonneg _) _)
  unfold fieldNorm
  refine (Real.rpow_le_rpow (Finset.sum_nonneg fun x _ =>
    mul_nonneg (hc x).le (Real.rpow_nonneg (abs_nonneg _) _)) h1 (by norm_num)).trans ?_
  rw [Real.mul_rpow (by norm_num) hS]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hS _)
  rw [← Real.sqrt_eq_rpow]
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

/-- `‖f‖_{L¹}` changes by at most the factor `2` when the masses change by at most `2`. -/
private theorem psj_field_one (h : ∀ x, c x ≤ 2 * c' x) (f : Site l → ℝ) :
    fieldNorm 1 c f ≤ 2 * fieldNorm 1 c' f := by
  simp only [fieldNorm, Real.rpow_one, div_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x) (abs_nonneg _)

/-- The triangle inequality in `L²(c)`. -/
private theorem psj_field_add (hc : ∀ x, 0 < c x) (f f' : Site l → ℝ) :
    fieldNorm 2 c (f + f') ≤ fieldNorm 2 c f + fieldNorm 2 c f' := by
  have e : ∀ g : Site l → ℝ, fieldNorm 2 c g =
      (∑ x, |Real.sqrt (c x) * g x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := fun g => by
    unfold fieldNorm
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _),
      Real.rpow_two (Real.sqrt _), Real.sq_sqrt (hc x).le]
  rw [e, e, e]
  have h := Real.Lp_add_le Finset.univ (fun x => Real.sqrt (c x) * f x)
    (fun x => Real.sqrt (c x) * f' x) (p := 2) (by norm_num)
  simpa only [Pi.add_apply, mul_add] using h

end Norms

/-! ### The bounds after the first join -/

section Join

/-- The Hilbert operator bound adds. -/
private theorem psj_op_add {M M' : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : OpNormLe M s) (h' : OpNormLe M' t) : OpNormLe (M + M') (s + t) := by
  open scoped Matrix.Norms.L2Operator in
  exact (lateSmoothSteps_opNormLe_iff (add_nonneg hs ht)).2 ((norm_add_le _ _).trans
    (add_le_add (lateSmoothSteps_norm_le hs h) (lateSmoothSteps_norm_le ht h')))

/-- The Hilbert operator bound at a larger constant. -/
private theorem psj_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h : OpNormLe M s) : OpNormLe M t := fun v =>
  (h v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A bound of a complex field operator on `L²(c)` is nonnegative. -/
private theorem psj_cfieldOp_nonneg {c : Site l → ℝ} (hc : ∀ x, 0 < c x)
    {M : Matrix (Site l) (Site l) ℂ} {t : ℝ} (h : CFieldOpLe 2 c M t) : 0 ≤ t := by
  have h1 := h fun _ => 1
  have h2 : 0 < cFieldNorm 2 c (fun _ : Site l => (1 : ℂ)) := by
    unfold cFieldNorm
    refine Real.rpow_pos_of_pos (Finset.sum_pos (fun x _ => ?_) Finset.univ_nonempty) _
    simpa using hc x
  have h4 : 0 ≤ cFieldNorm 2 c (M *ᵥ fun _ : Site l => (1 : ℂ)) :=
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc x).le (Real.rpow_nonneg (norm_nonneg _) _)) _
  by_contra h3
  have := mul_neg_of_neg_of_pos (not_le.1 h3) h2
  linarith

variable {d d' : RespData l}

/-- The field of a positive solution is the diagonal of its resolvent. -/
private theorem psj_diag (hd : RootState d) (x : Site l) : d.ν x = d.G x x := by
  obtain ⟨-, -, H, E', -, hν, hG⟩ := hd
  rw [hG]
  exact hν.2.1 x

/-- The masses after a join whose field moves by at most `ξ ≤ 1/10`, for `y ≥ 1/2`. -/
private theorem psj_mass (hd : RootState d) (hm : d'.m = d.m) (hβ : d'.β = d.β) {ξ : ℝ}
    (hξ : ξ ≤ 1 / 10) (hy : ∀ x, 1 / 2 ≤ d.y x) (hν : ∀ x, ‖d'.ν x - d.ν x‖ ≤ ξ) (x : Site l) :
    d.mass x ≤ 2 * d'.mass x ∧ d'.mass x ≤ 2 * d.mass x := by
  have hh : 0 < d.h := div_pos hd.1 hd.2.1
  have hh' : d'.h = d.h := by unfold RespData.h; rw [hm, hβ]
  have h1 : |d'.y x - d.y x| ≤ ξ := by
    refine le_trans ?_ (hν x)
    have := Complex.abs_im_le_norm (d'.ν x - d.ν x)
    rwa [Complex.sub_im] at this
  have h2 := abs_le.1 h1
  have h3 := hy x
  unfold RespData.mass
  rw [hh']
  constructor
  · have : d.y x ^ 2 ≤ 2 * d'.y x ^ 2 := by nlinarith
    nlinarith
  · have : d'.y x ^ 2 ≤ 2 * d.y x ^ 2 := by nlinarith
    nlinarith

/-- The bounds before the first join from which the first join gives (14.2) [wa:ordinary] and the
first line of (14.3) [wa:spatial] with the constants of Proposition 8 [wa:prop]: (14.2) with smaller
constants `C_{P,1}, C₁, Δ₁`, the split (13.5) [cl:smooth], one eighth of the allowance `B`, half of
the allowance `A²`, and the spatial line with the constant `C₁`. -/
structure prop_PreFacts (d d₀ : RespData l) (c₀ s : ℝ) (m : ℂ)
    (𝔟 Λ A B CP₁ C₁ Δ₁ Ca aS bS R : ℝ) (Fam : Set (Site l → ℝ)) : Prop where
  /-- A positive solution. -/
  root : RootState d
  /-- (14.2) [wa:ordinary] with the smaller constants. -/
  ord : Ordinary d d₀ c₀ s m 𝔟 Λ A B CP₁ C₁ Δ₁
  /-- The split (13.5) [cl:smooth]. -/
  smooth : SmoothSplit d Ca (𝔟 ^ (-(dExp / 4000)))
  /-- The scalar moment against one eighth of the allowance. -/
  moment : d.J 0 ≤ B / 8
  /-- The mixed norm against half of the allowance. -/
  mixed : MixLe d.mass d.C (1 / 2 * A ^ 2)
  /-- The first line of (14.3) [wa:spatial] with the constant `C₁`. -/
  spatial : SpatialFirst d Fam aS bS R C₁

set_option maxHeartbeats 800000 in
-- the twelve lines of (14.2) are proved in one statement with many real parameters
/-- (14.2) [wa:ordinary] and the first line of (14.3) [wa:spatial] after a join: the outputs
(15.3) [co:active], (15.4) [co:passive], (15.5) [co:weighted] of Proposition 9 [co:jump] move the
bounds `prop_PreFacts` by `O(𝔟^{−b_j})`, which the room between the two sets of constants absorbs.
The line of `𝒱` comes from (13.9) [cl:basic] at the new state, with the universal constant `C_b`. -/
theorem prop_start_join : ∃ Cb : ℝ, 0 < Cb ∧ ∀ (l : ℕ) [NeZero l] (d d' d₀ : RespData l)
    (c₀ s s₀ : ℝ) (m : ℂ) (𝔟 Ab B₀ Λ : ℝ) (A : ℝ → ℝ) (B CP₁ C₁ Δ₁ Ca CP C Δ aS aEnd bS : ℝ)
    (Fam : Set (Site l → ℝ)) (ℰ : Matrix (Site l) (Site l) ℝ),
    prop_PreFacts d d₀ c₀ s m 𝔟 Λ (A s) B CP₁ C₁ Δ₁ Ca aS bS (capLen 𝔟 s₀ s) Fam →
    RootState d' → d'.m = d.m → d'.β = d.β → JoinOK 𝔟 Ab aEnd bS A s₀ d d' ℰ s →
    (∀ F ∈ Fam, LipOne F) → 0 < m.im → 1 < 𝔟 → 0 < A s → 𝔟 ^ (-bjExp) * A s ^ 4 ≤ B →
    0 ≤ Λ → 0 ≤ B₀ → Real.log l ≤ (B₀ + 1) * Λ → 0 ≤ CP₁ → 0 ≤ Ca →
    0 ≤ aS → aS ≤ aEnd * kwExp / (1600 * Ab) →
    𝔟 ^ (-bjExp) ≤ 1 / 10 → 0 ≤ Δ₁ → Δ₁ + 2 * 𝔟 ^ (-bjExp) ≤ Δ → Δ ≤ 1 / 2 →
    9 / 4 * (𝔟 ^ (-(dExp / 4000)) + 𝔟 ^ (-bjExp)) ≤ 𝔟 ^ (-(dExp / 10000)) →
    𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 → 2 * CP₁ + 1 ≤ CP → 3 * Ca ≤ CP →
    Cb * (B₀ + 1) ≤ C → 0 ≤ C₁ → (Real.sqrt C₁ + 1) ^ 2 ≤ C →
    Ordinary d' d₀ c₀ s m 𝔟 Λ (A s) B CP C Δ ∧ SpatialFirst d' Fam aS bS (capLen 𝔟 s₀ s) C := by
  obtain ⟨Cb, hCb, hbas⟩ := ord_basic
  refine ⟨Cb, hCb, ?_⟩
  intro l _ d d' d₀ c₀ s s₀ m 𝔟 Ab B₀ Λ A B CP₁ C₁ Δ₁ Ca CP C Δ aS aEnd bS Fam ℰ hpre hd' hm hβ hJ
    hFam hY h𝔟 hA hAB hΛ hB₀ hlog hCP₁ hCa haS haS' hξ hΔ₁ hΔ hΔ2 hQs hQ4 hCP hCPa hCb' hC₁ hC
  obtain ⟨hd, hord, hsm, hJB, hmix, hsp⟩ := hpre
  obtain ⟨o1, o2, o3, -, o5, -, o7, -, -, o10, o11, -⟩ := hord
  obtain ⟨-, ⟨⟨⟨t₁, t₂, ht, ht₂, hG, hQ⟩, ⟨u₁, u₂, hu, hQd, hP⟩,
    ⟨v₁, v₂, hv, hQs1, hPs⟩⟩, hL1, hL2⟩,
    hpas, hW⟩ := hJ
  have h𝔟0 : 0 < 𝔟 := by linarith
  obtain ⟨ξ, hξd⟩ : ∃ ξ : ℝ, ξ = 𝔟 ^ (-bjExp) := ⟨_, rfl⟩
  have hξ0 : 0 < ξ := hξd ▸ Real.rpow_pos_of_pos h𝔟0 _
  rw [← hξd] at hW hpas hL1 hL2 ht hu hv hAB hξ hΔ hQs
  have hc : ∀ x, 0 < d.mass x := (field_markov d hd).2.2.2.2.1
  have hc' : ∀ x, 0 < d'.mass x := (field_markov d' hd').2.2.2.2.1
  have hmpos : 0 < d.m := hd.2.1
  -- the field
  have hν : ∀ x, ‖d'.ν x - d.ν x‖ ≤ ξ := fun x => by
    rw [psj_diag hd, psj_diag hd']
    exact (hG x x).trans (by linarith)
  have hyim : ∀ (e : RespData l) (t : ℝ), (∀ x, ‖e.ν x - m / (m.im : ℂ)‖ ≤ t) →
      ∀ x, 1 - t ≤ e.y x ∧ e.y x ≤ 1 + t := fun e t h x => by
    have := abs_le.1 (rowNode_y hY h x)
    constructor <;> linarith
  have hy : ∀ x, 1 / 2 ≤ d.y x := fun x => by linarith [(hyim d Δ₁ o1 x).1]
  have hcc := psj_mass hd hm hβ hξ hy hν
  have q1 : ∀ x, ‖d'.ν x - m / (m.im : ℂ)‖ ≤ Δ := fun x => by
    calc ‖d'.ν x - m / (m.im : ℂ)‖ ≤ ‖d'.ν x - d.ν x‖ + ‖d.ν x - m / (m.im : ℂ)‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ Δ := by linarith [hν x, o1 x]
  -- the form order
  have hsmul : ∀ (r : ℝ) (M : Matrix (Site l) (Site l) ℝ) (f : Site l → ℝ),
      f ⬝ᵥ ((r • M) *ᵥ f) = r * (f ⬝ᵥ (M *ᵥ f)) := fun r M f => by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hR0 : ∀ f : Site l → ℝ, 0 ≤ f ⬝ᵥ (refL d₀.Lap c₀ s *ᵥ f) := fun f => by
    have h1 := (field_markov d hd).2.2.2.2.2.1 f
    have h2 := o3 f
    rw [zero_mulVec, dotProduct_zero] at h1
    rw [hsmul] at h2
    exact nonneg_of_mul_nonneg_right (h1.trans h2) (by linarith)
  have q2 : LoewnerLe ((1 - Δ) • refL d₀.Lap c₀ s) d'.Lap := fun f => by
    have h1 := hL1 f
    have h2 := o2 f
    have h3 := hR0 f
    rw [hsmul] at h1 h2 ⊢
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - ξ)
    have h5 : 1 - Δ ≤ (1 - ξ) * (1 - Δ₁) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 h3
    nlinarith
  have q3 : LoewnerLe d'.Lap ((1 + Δ) • refL d₀.Lap c₀ s) := fun f => by
    have h1 := hL2 f
    have h2 := o3 f
    have h3 := hR0 f
    rw [hsmul] at h1 h2 ⊢
    have h4 := mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 + ξ)
    have h5 : (1 + ξ) * (1 + Δ₁) ≤ 1 + Δ := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 h3
    nlinarith
  -- the analytic gap
  obtain ⟨T, Rm, e, hPTR, -, hTsym, -, hTsup, hRb, he, hsum⟩ := hsm
  have hop0 : 0 ≤ opNorm (analyticQ d.G d.β) := Real.sInf_nonneg fun _ h => h.1
  have hq0 : 0 < 𝔟 ^ (-(dExp / 4000)) := Real.rpow_pos_of_pos h𝔟0 _
  have q4 : OpNormLe (analyticQ d'.G d'.β) (𝔟 ^ (-(dExp / 10000))) := by
    have h1 := psj_op_add hop0 ht₂ (opNormLe_opNorm (analyticQ d.G d.β)) hQ
    rw [add_sub_cancel] at h1
    have ht₁ : 0 ≤ t₁ := (norm_nonneg _).trans (hG 0 0)
    exact psj_op_mono (add_nonneg hop0 ht₂) (by linarith) h1
  -- the first moment of the analytic kernel
  have hone : (⨆ z : Site l, ‖(fun _ : Site l => (1 : ℂ)) z‖) = 1 := by simp
  have honeR : (⨆ z : Site l, |(fun _ : Site l => (1 : ℝ)) z|) = 1 := by simp
  have hv₂ : 0 ≤ v₂ := by
    have := (abs_nonneg _).trans (hPs (fun _ => 1) 0)
    rwa [honeR, mul_one] at this
  have q5 : ∀ x, ‖(d'.Qd *ᵥ fun _ => 1) x‖ ≤ Δ := fun x => by
    have h1 := hQs1 (fun _ => 1) x
    rw [hone, mul_one, sub_mulVec, Pi.sub_apply] at h1
    have h2 := norm_le_norm_add_norm_sub' ((d'.Qd *ᵥ fun _ => 1) x) ((d.Qd *ᵥ fun _ => 1) x)
    linarith [o5 x]
  -- the weighted lines of the join
  have hR : 0 < capLen 𝔟 s₀ s := lt_max_of_lt_left one_pos
  have hB0 : 0 < B := lt_of_lt_of_le (mul_pos hξ0 (pow_pos hA 4)) hAB
  have q6 : d'.J 0 ≤ B := by
    obtain ⟨-, -, h4, -⟩ := hW 0 le_rfl (haS.trans haS')
    obtain ⟨b4, hb4⟩ : ∃ b4 : ℝ, b4 = B ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
    have hb40 : 0 < b4 := hb4 ▸ Real.rpow_pos_of_pos hB0 _
    have hb : b4 ^ 4 = B := by
      rw [hb4, ← Real.rpow_natCast, ← Real.rpow_mul hB0.le]
      norm_num
    have hroot4 : ∀ {u v : ℝ}, 0 ≤ u → 0 ≤ v → u ≤ v ^ 4 → u ^ (1 / 4 : ℝ) ≤ v :=
      fun {u v} hu hv huv => by
        refine (Real.rpow_le_rpow hu huv (by norm_num)).trans_eq ?_
        rw [← Real.rpow_natCast v 4, ← Real.rpow_mul hv]
        norm_num
    have h5 : ξ * A s ≤ 1 / 4 * b4 := by
      refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, hb]
      have h6 : ξ ^ 3 ≤ 1 / 1000 := by
        have := pow_le_pow_left₀ hξ0.le hξ 3
        norm_num at this ⊢
        exact this
      calc ξ ^ 4 * A s ^ 4 = ξ ^ 3 * (ξ * A s ^ 4) := by ring
        _ ≤ 1 / 1000 * B := mul_le_mul h6 hAB (by positivity) (by norm_num)
        _ ≤ _ := by nlinarith
    have h6 : (2 * (B / 8)) ^ (1 / 4 : ℝ) ≤ 3 / 4 * b4 := by
      refine hroot4 (by positivity) (by positivity) ?_
      rw [mul_pow, hb]
      nlinarith
    unfold RespData.J
    refine ciSup_le fun x => ?_
    have h7 := rowExpStart_joinFourth (q := 0) (b := bS) hd hd' hm hβ hR (C := 1) zero_le_one
      (W := fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => by simp) (fun z => (hcc z).1) x
      ((hW 0 le_rfl (haS.trans haS')).2.2.1 x) (θ := B / 8) (by
        refine le_trans (le_of_eq ?_) ((le_ciSup (f := fun a => ∑ b, d.mass b *
          d.rho a b ^ (2 * 0) * d.D a b ^ 2) (Set.finite_range _).bddAbove x).trans hJB)
        exact Finset.sum_congr rfl fun z _ => by simp)
    have h8 : ∑ z, d'.mass z * d'.rho x z ^ (2 * 0) * d'.D x z ^ 2 =
        ∑ z, d'.mass z * (1 : ℝ) ^ 4 * d'.D x z ^ 2 :=
      Finset.sum_congr rfl fun z _ => by simp
    rw [h8]
    refine h7.trans ?_
    rw [one_mul, ← hb]
    exact pow_le_pow_left₀ (by positivity) (by rw [hb]; linarith) 4
  -- the drift
  have q8 : OpNormLe d'.Vc (C * (1 + Λ) * Real.sqrt (d'.J 0 / d'.m)) := by
    have h1 := (hbas l d' hd' (psj_op_mono (Real.rpow_nonneg h𝔟0.le _) hQ4 q4) Δ hΔ2
      (hyim d' Δ q1)).2
    have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne l)
    have h2 : 0 ≤ Real.log l := Real.log_nonneg hl1
    refine psj_op_mono (mul_nonneg (mul_nonneg hCb.le (by linarith)) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)) h1
    calc Cb * (1 + Real.log l) ≤ Cb * ((B₀ + 1) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left (by linarith) hCb.le
      _ = Cb * (B₀ + 1) * (1 + Λ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCb' (by linarith)
  -- the mixed norms
  have hA2 : 0 < A s ^ 2 := pow_pos hA 2
  have q9 : MixLe d'.mass d'.C (A s ^ 2) := by
    obtain ⟨-, -, -, w₁, w₂, hw, hw1, hw2⟩ := hW 0 le_rfl (haS.trans haS')
    have hw₂ : 0 ≤ w₂ := terminalCells_mix_nonneg hc' (hw2 {0} (Finset.singleton_nonempty 0))
    refine psj_mix_mono hc' ?_ (psj_mix_add hc' (psj_mix_mass hc hc' hcc (by positivity) hmix) hw1)
    nlinarith
  have h𝔟a : 1 ≤ 𝔟 ^ aExp := Real.one_le_rpow h𝔟.le (by norm_num [aExp])
  have q10 : ∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d'.C w x x).re / (d'.m * d'.mass x) ≤ CP := by
    intro w hw x
    have h1 := (abs_le.1 ((hpas w hw).1 x)).2
    have h2 := o10 w hw x
    have h3 : w ^ (-(0.015 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
    have h4 : ξ * ((passiveN d.C w x x).re / (d.m * d.mass x) + w ^ (-(0.015 : ℝ))) ≤
        ξ * (CP₁ + 1) := mul_le_mul_of_nonneg_left (by linarith) hξ0.le
    nlinarith
  have q11 : ∀ w : ℝ, 1 ≤ w → MixLe d'.mass (passiveN d'.C w) (CP * 𝔟 ^ aExp * A s ^ 2) := by
    intro w hw
    refine psj_mix_mono hc' ?_ ((hpas w hw).2.1 _ (o11 w hw))
    have h3 : w ^ (-(0.02 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hw (by norm_num)
    have h4 : 0 < 𝔟 ^ aExp * A s ^ 2 := by positivity
    have h5 : ξ * A s ^ 2 * w ^ (-(0.02 : ℝ)) ≤ ξ * (𝔟 ^ aExp * A s ^ 2) := by
      calc ξ * A s ^ 2 * w ^ (-(0.02 : ℝ)) ≤ ξ * A s ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ ≤ _ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hA2.le h𝔟a) hξ0.le
    calc (1 + ξ) * (CP₁ * 𝔟 ^ aExp * A s ^ 2) + ξ * A s ^ 2 * w ^ (-(0.02 : ℝ)) ≤
          ((1 + ξ) * CP₁ + ξ) * (𝔟 ^ aExp * A s ^ 2) := by linarith
      _ ≤ CP * (𝔟 ^ aExp * A s ^ 2) := mul_le_mul_of_nonneg_right (by nlinarith) h4.le
      _ = _ := by ring
  -- the smoothing line
  have q12 : ∀ f : Site l → ℝ, fieldNorm 2 d'.mass (pKer d' *ᵥ f) ≤
      CP * fieldNorm 1 d'.mass f + 𝔟 ^ (-(dExp / 10000)) * fieldNorm 2 d'.mass f := fun f => by
    have h1 := smooth_line_of_split (M := pKer d) hc hCa he
      (fun a b => by simp only [pKer, of_apply]; exact hPTR a b) hTsym hTsup hRb f
    have h2 := hP f
    have hu₁ := psj_cfieldOp_nonneg hc hQd
    have e1 : pKer d' *ᵥ f = pKer d *ᵥ f + (pKer d' - pKer d) *ᵥ f := by
      rw [sub_mulVec]; abel
    have h3 := psj_field_two (c := d'.mass) (c' := d.mass) hc' (fun x => (hcc x).2) (pKer d' *ᵥ f)
    have h4 := psj_field_add hc (pKer d *ᵥ f) ((pKer d' - pKer d) *ᵥ f)
    rw [← e1] at h4
    have h5 := psj_field_one (c := d.mass) (c' := d'.mass) (fun x => (hcc x).1) f
    have h6 := psj_field_two (c := d.mass) (c' := d'.mass) hc (fun x => (hcc x).1) f
    have n1 := psj_field_nonneg hc' 1 f
    have n2 := psj_field_nonneg hc' 2 f
    have n3 := psj_field_nonneg hc 2 f
    have h7 := mul_le_mul_of_nonneg_left h5 hCa
    have h8 : (e + u₂) * fieldNorm 2 d.mass f ≤
        (𝔟 ^ (-(dExp / 4000)) + ξ) * (3 / 2 * fieldNorm 2 d'.mass f) :=
      mul_le_mul (by linarith) h6 n3 (by positivity)
    have h9 := mul_le_mul_of_nonneg_right hCPa n1
    have h10 := mul_le_mul_of_nonneg_right hQs n2
    linarith
  refine ⟨⟨q1, q2, q3, q4, q5, q6, by rw [hm]; exact o7, q8, q9, q10, q11, q12⟩, fun x => ?_,
    fun w hw F hF σ hσ => ?_⟩
  · -- the spatial kernel
    have hq : 0 ≤ aS / 2 := by linarith
    obtain ⟨⟨⟨w₁, w₂, hw, hw₁, -, hw2⟩, -, -⟩, -⟩ := hW (aS / 2) hq (by linarith)
    have hsq : ∀ r : ℝ, Real.exp (aS / 2 * r ^ bS) ^ 2 = Real.exp (aS * r ^ bS) := fun r => by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    have h1 := rowExpStart_joinRow (q := aS / 2) (b := bS) hd hd' hm hβ hR (C := 1) zero_le_one
      (W := fun r => Real.exp (aS / 2 * r ^ bS)) (fun _ _ => (Real.exp_pos _).le)
      (fun _ _ => by rw [one_mul]) x ((hw2 x).trans (by linarith : w₂ ≤ ξ)) (θ := C₁) (by
        simp only [hsq]
        exact hsp.1 x)
    simp only [hsq] at h1
    refine h1.trans (le_trans (pow_le_pow_left₀ (by positivity) ?_ 2) hC)
    linarith
  · -- the conjugated resolvents
    obtain ⟨⟨⟨w₁, w₂, hw', hw₁, hw1, hw2⟩, -, -⟩, -⟩ := hW aS haS haS'
    have hw₂ : 0 ≤ w₂ := (psj_wNorm_nonneg hc 2 _).trans (hw2 0)
    have h1 := hsp.2 w hw F hF σ hσ
    have h2 := hw1 w hw F (hFam F hF) σ hσ
    have hW' : ∀ σ : ℝ, expWeight d' aS bS (capLen 𝔟 s₀ s) σ F =
        expWeight d aS bS (capLen 𝔟 s₀ s) σ F := fun σ => by
      unfold expWeight RespData.h
      rw [hm, hβ]
    have h3 := psj_op_add hC₁ hw₁ h1 h2
    rw [← Matrix.add_mul, ← Matrix.mul_add, ← smul_add, add_sub_cancel] at h3
    rw [hW', hW']
    refine psj_op_mono (add_nonneg hC₁ hw₁) ?_ h3
    nlinarith [Real.sq_sqrt hC₁, Real.sqrt_nonneg C₁]

end Join

/-! ### The state at the first join -/

section Root

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The corrected state after a join with an existing root and a unique fixed point in the
`t_*`-ball is a positive solution with the parameters `K, β` of the incoming state: its field is
`ν + yu` with `|u| ≤ t_* < 1`, which is not zero, so the root search succeeds. -/
theorem prop_start_root {E 𝔪 𝔟 ρ : ℝ} {m : ℂ} {g : GridNodes n}
    {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (hs : ∀ j ω, (ℰ j ω).IsSymm) {k : ℕ → ℕ} (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hY : 0 < m.im)
    (h𝔟 : 1 < 𝔟) {ω : GridSpace (Site l) n Ωs} {j : ℕ}
    (hpre : (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).isSome)
    (hd : RootState (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j))
    (hok : JumpOk (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j) (ℰ j ω) (tStar 𝔟)) :
    (stageRootE E 𝔪 𝔟 ρ m g ℰ k ω (k j)).isSome ∧
      RootState (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)) ∧
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)).m = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).m ∧
      (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)).β = (stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).β := by
  have he := prop_asm_data_join E 𝔪 𝔟 ρ m g hs hk h𝔪 hY hpre hok
  have hst := prop_asm_data_state E 𝔪 𝔟 ρ m g hs hk h𝔪 hY h𝔟 ω (hk.monotone (Nat.zero_le j))
  generalize stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j = d at *
  have hy := fixed_y_pos hd
  have ht : tStar 𝔟 < 1 := by
    unfold tStar
    exact Real.rpow_lt_one_of_one_lt_of_neg h𝔟 (by norm_num [bcExp, kwExp])
  have hν : (stageDataE E 𝔪 𝔟 ρ m g ℰ k ω (k j)).ν ≠ 0 := by
    intro h0
    rw [he] at h0
    unfold jumpState at h0
    rw [dite_eq_left hok] at h0
    have h1 := congrFun h0 0
    have h2 := (hok.exists.choose_spec.1 0).trans_lt ht
    simp only [Pi.zero_apply] at h1
    have h3 := congrArg Complex.im h1
    rw [Complex.add_im, Complex.im_ofReal_mul, Complex.zero_im] at h3
    have h4 := (abs_le.1 (Complex.abs_im_le_norm (hok.exists.choose 0))).1
    have h5 : 0 < d.y 0 * (1 + (hok.exists.choose 0).im) := mul_pos (hy 0) (by linarith)
    change d.y 0 + _ = 0 at h3
    linarith
  obtain ⟨h1, h2⟩ := hst.resolve_right fun h => hν h.2
  refine ⟨h1, h2, ?_, ?_⟩ <;>
  · rw [he]
    unfold jumpState
    rw [dite_eq_left hok]

end Root

/-! ### Large scales at the central frame -/

/-- `𝔟` is large when `𝔪` is, since `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem psj_large {Ab : ℝ} (hAb : 1 ≤ Ab) (M : ℝ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ,
    𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → M ≤ 𝔟 := by
  refine ⟨(max 1 M) ^ Ab, fun 𝔪 𝔟 h𝔪 h𝔟 hb => ?_⟩
  have h1 : (0 : ℝ) ≤ max 1 M := zero_le_one.trans (le_max_left _ _)
  have h2 := (Real.rpow_le_rpow_iff h1 h𝔟.le (by linarith : 0 < Ab)).1 (h𝔪.trans hb)
  exact (le_max_right _ _).trans h2

/-- A negative power of `𝔟` absorbs a constant for all large `𝔪`. -/
private theorem psj_small {Ab : ℝ} (hAb : 1 ≤ Ab) (K : ℝ) {e : ℝ} (he : 0 < e) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab → K * 𝔟 ^ (-e) ≤ 1 := by
  obtain ⟨𝔪₀, h⟩ := psj_large hAb ((max 1 K) ^ (1 / e))
  refine ⟨𝔪₀, fun 𝔪 𝔟 h𝔪 h𝔟 hb => ?_⟩
  have h1 : (0 : ℝ) < max 1 K := lt_of_lt_of_le one_pos (le_max_left _ _)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg h1.le _) (h 𝔪 𝔟 h𝔪 h𝔟 hb) he.le
  rw [← Real.rpow_mul h1.le, one_div_mul_cancel he.ne', Real.rpow_one] at h2
  rw [Real.rpow_neg h𝔟.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔟 _)]
  exact (le_max_right _ _).trans h2

/-- The sizes at the central frame for all large `𝔪`: `1 < 𝔟 ≤ 𝔪²`, `Y ≥ 1`,
`𝔪^{1/2} ≤ K ≤ 𝔪`, and the first join at the time `s₀`. -/
private theorem psj_sizes (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab) :
    ∃ 𝔪₀ : ℝ, ∀ (B₀ L₀ Ag 𝔪 𝔟 : ℝ) (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ)
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), 𝔪₀ ≤ 𝔪 →
      (centralFrame aE cg Cg).frame Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
      2 ≤ 𝔪 ∧ 1 < 𝔟 ∧ 𝔟 ≤ 𝔪 ^ (2 : ℝ) ∧ 1 ≤ m.im ∧
        𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 / m.im ∧ 𝔪 / m.im ≤ 𝔪 ∧ k 0 ≤ n ∧
        gridTime g (k 0) = dExp * Real.log 𝔟 := by
  obtain ⟨𝔪₁, h𝔪₁, h1⟩ := typicalImproveSteps_largeY aE haE 1
  obtain ⟨𝔪₂, -, h2⟩ := stb_log_large (K0 := 0) (K1 := 1) (K2 := 1) (e := 1 / 2) le_rfl
    zero_le_one one_pos (by norm_num)
  obtain ⟨𝔪₃, h3⟩ := psj_large hAb 2
  refine ⟨max 𝔪₁ (max 𝔪₂ 𝔪₃), fun B₀ L₀ Ag 𝔪 𝔟 l _ E m n g N k h𝔪 hf => ?_⟩
  simp only [max_le_iff] at h𝔪
  obtain ⟨m1, m2, m3⟩ := h𝔪
  obtain ⟨h𝔟, h𝔟2, h𝔪𝔟, -, hl32, -, hE, hm, -, -, hk⟩ := hf
  have h𝔪2 : 2 ≤ 𝔪 := h𝔪₁.trans m1
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hb2 := h3 𝔪 𝔟 m3 h𝔟 h𝔪𝔟
  obtain ⟨-, a2, a3, -, -⟩ := h1 𝔪 m1 l ((pow_le_pow_right₀ h𝔪1 (by norm_num)).trans hl32) E hE
    m hm
  have hY0 : 0 < m.im := by linarith
  have hlog := h2 𝔪 m2
  rw [zero_add, one_mul, div_one] at hlog
  refine ⟨h𝔪2, by linarith, ?_, a2, ?_, div_le_self h𝔪0.le a2,
    (hk.1.monotone (Nat.zero_le N)).trans hk.2.1, hk.2.2.1⟩
  · rw [Real.rpow_two]; nlinarith
  · rw [le_div_iff₀ hY0]
    calc 𝔪 ^ (1 / 2 : ℝ) * m.im ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) := by
          gcongr
          linarith
      _ = 𝔪 := by rw [← Real.rpow_add h𝔪0]; norm_num

/-- The allowances (14.1) [wa:caps] at the central frame have the properties `prop_CapsBody` that
the step units ask, for all large `𝔪`. -/
theorem prop_start_caps (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF L₀s : ℝ)
    {t2 : Tier2} (h2 : t2.OK) :
    AsmTail (centralFrame aE cg Cg) Ab B₀ CF L₀s (prop_CapsBody centralCaps t2) := by
  obtain ⟨m₁, h1⟩ := caps_capHyp t2.Bs Ab h2.2.2.1 hAb
  obtain ⟨m₂, h2⟩ := psj_sizes aE cg Cg haE hAb
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ _ => ⟨0, max m₁ m₂, ?_⟩⟩⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _
  obtain ⟨h𝔪2, h𝔟1, h𝔟𝔪, hY1, hKlo, hKhi, -, -⟩ :=
    h2 B₀ L₀ 0 𝔪 𝔟 l E m n g N k (le_of_max_le_right h𝔪) hf
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 (by linarith)
  refine ⟨h1 𝔪 𝔟 _ (le_of_max_le_left h𝔪) h𝔟0 hf.2.1 hf.2.2.1 hKlo hKhi, ?_⟩
  change capA (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 4 ≤ _
  generalize 𝔪 / m.im = K at *
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = K ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)) := ⟨_, rfl⟩
  have hx4 : x ^ 4 = K * 𝔟 ^ (-(dExp / 250)) := by
    rw [hx, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hK0.le,
      ← Real.rpow_mul h𝔟0.le, show (1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    congr 2
    push_cast
    ring
  have hyx : 𝔟 ^ aExp ≤ x := by
    have h1 : 𝔟 ^ (aExp + dExp / 1000) ≤ K ^ (1 / 4 : ℝ) := by
      calc 𝔟 ^ (aExp + dExp / 1000) ≤ (𝔪 ^ (2 : ℝ)) ^ (aExp + dExp / 1000) :=
            Real.rpow_le_rpow h𝔟0.le h𝔟𝔪 (by norm_num [aExp, dExp])
        _ = 𝔪 ^ (2 * (aExp + dExp / 1000)) := by rw [← Real.rpow_mul h𝔪0.le]
        _ ≤ 𝔪 ^ (1 / 2 * (1 / 4) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [aExp, dExp])
        _ = (𝔪 ^ (1 / 2 : ℝ)) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_mul h𝔪0.le]
        _ ≤ K ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hKlo (by norm_num)
    calc 𝔟 ^ aExp = 𝔟 ^ (aExp + dExp / 1000) * 𝔟 ^ (-(dExp / 1000)) := by
          rw [← Real.rpow_add h𝔟0]; congr 1; ring
      _ ≤ x := by rw [hx]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hA : capA K 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) = x + 𝔟 ^ aExp := by
    unfold capA
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one, hx]
  have hb0 : 0 < 𝔟 ^ aExp := Real.rpow_pos_of_pos h𝔟0 _
  rw [hA]
  calc (x + 𝔟 ^ aExp) ^ 4 ≤ (2 * x) ^ 4 :=
        pow_le_pow_left₀ (by linarith) (by linarith) 4
    _ = 16 * K * 𝔟 ^ (-(dExp / 250)) := by rw [mul_pow, hx4]; ring

/-! ### The start event at the state before the first join -/

/-- `ε(s₀) ≤ 𝔟^{−d/10}/8` from the two ranges of (13.4) [cl:envelope]. -/
private theorem psj_eps {ε K Y 𝔟 𝔪 Ca Bc : ℝ} (hK : 0 < K) (hY : 1 ≤ Y) (h𝔟 : 1 < 𝔟)
    (h𝔪 : 2 ≤ 𝔪) (h𝔟𝔪 : 𝔟 ≤ 𝔪 ^ (2 : ℝ)) (hKm : 𝔪 ^ (1 / 2 : ℝ) ≤ K)
    (h1 : dExp * Real.log 𝔟 ≤ 3 * Real.log Y → ε ≤ Ca * Real.exp (-(dExp * Real.log 𝔟)) / Y ^ 2)
    (h2 : 3 * Real.log Y ≤ dExp * Real.log 𝔟 →
      ε ≤ envPlus Bc K Y (3 * Real.log Y) (dExp * Real.log 𝔟))
    (hCa0 : 0 < Ca) (hCa : 8 * Ca * 𝔟 ^ (-(9 * dExp / 10)) ≤ 1) (hBc : (16 * Bc) ^ 4 ≤ 𝔪)
    (hBc0 : 0 < Bc) (h8 : 64 * 𝔟 ^ (-(3 * dExp / 20)) ≤ 1) :
    ε ≤ 1 / 8 * 𝔟 ^ (-(dExp / 10)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := by linarith
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY
  have hu : 0 < 𝔟 ^ (-(dExp / 10)) := Real.rpow_pos_of_pos h𝔟0 _
  have he : ∀ c : ℝ, Real.exp (-(c * Real.log 𝔟)) = 𝔟 ^ (-c) := fun c => by
    rw [Real.rpow_def_of_pos h𝔟0]; ring_nf
  rcases le_total (dExp * Real.log 𝔟) (3 * Real.log Y) with hc | hc
  · refine (h1 hc).trans ((div_le_self (by positivity) (one_le_pow₀ hY)).trans ?_)
    have e : (𝔟 : ℝ) ^ (-dExp) = 𝔟 ^ (-(9 * dExp / 10)) * 𝔟 ^ (-(dExp / 10)) := by
      rw [← Real.rpow_add h𝔟0]; ring_nf
    rw [he, e]
    have := mul_le_mul_of_nonneg_right hCa hu.le
    linarith
  · refine (h2 hc).trans ?_
    have t1 : Bc / K ≤ 1 / 16 * 𝔟 ^ (-(dExp / 10)) := by
      have q1 : 16 * Bc ≤ 𝔪 ^ (1 / 4 : ℝ) := by
        have q := Real.rpow_le_rpow (by positivity) hBc (by norm_num : (0 : ℝ) ≤ 1 / 4)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at q
      have q2 : 𝔪 ^ (-(1 / 4 : ℝ)) ≤ 𝔟 ^ (-(dExp / 10)) := by
        have q := Real.rpow_le_rpow_of_nonpos h𝔟0 h𝔟𝔪 (show -(dExp / 10) ≤ 0 by norm_num [dExp])
        rw [← Real.rpow_mul h𝔪0.le] at q
        exact (Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num [dExp])).trans q
      have q3 : 𝔪 ^ (1 / 4 : ℝ) = 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (-(1 / 4 : ℝ)) := by
        rw [← Real.rpow_add h𝔪0]; norm_num
      have q4 : 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (-(1 / 4 : ℝ)) ≤ K * 𝔟 ^ (-(dExp / 10)) :=
        mul_le_mul hKm q2 (Real.rpow_nonneg h𝔪0.le _) hK.le
      rw [div_le_iff₀ hK]
      linarith
    have t2 : 4 * Y ^ (-4 : ℝ) * Real.exp (-(dExp * Real.log 𝔟 - 3 * Real.log Y) / 4) ≤
        1 / 16 * 𝔟 ^ (-(dExp / 10)) := by
      have e1 : Y ^ (-4 : ℝ) * Real.exp (-(dExp * Real.log 𝔟 - 3 * Real.log Y) / 4) =
          Real.exp (-(13 / 4 * Real.log Y)) * 𝔟 ^ (-(dExp / 4)) := by
        rw [Real.rpow_def_of_pos hY0, ← he, ← Real.exp_add, ← Real.exp_add]; ring_nf
      have e2 : (𝔟 : ℝ) ^ (-(dExp / 4)) = 𝔟 ^ (-(3 * dExp / 20)) * 𝔟 ^ (-(dExp / 10)) := by
        rw [← Real.rpow_add h𝔟0]; ring_nf
      have e3 : Real.exp (-(13 / 4 * Real.log Y)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have e4 := mul_le_mul_of_nonneg_right h8 hu.le
      have e5 := mul_le_of_le_one_left (Real.rpow_nonneg h𝔟0.le (-(dExp / 4))) e3
      rw [mul_assoc, e1]
      rw [e2] at e5 ⊢
      linarith
    unfold envPlus
    linarith

/-- The facts of the start event at the state before the first join of the central frame, for every
correction sequence: the root, a positive solution, (13.5) [cl:smooth], (13.6) [cl:passive] at every
width, and one eighth of the allowance `B(s₀)`. -/
private theorem psj_event (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab)
    (B₀ DS aρ CF : ℝ) {t2 : Tier2} (h2 : t2.OK) (t6 : Tier6) :
    AsmTail (centralFrame aE cg Cg) Ab B₀ CF t6.L₀s
      (fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ _ _ g _ k Fam =>
      ∀ ω ∈ (centralFrame aE cg Cg).start Ab B₀ DS aρ CF t2 t6 ⟨Cs, jmax, C, ϑ⟩ 𝔪 𝔟 l E m n Ωs g
          (k 0) ↑Fam ∩ startPot 𝔪 g (k 0),
      ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
        let d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0
        (stagePreRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g ℰ k ω 0).isSome ∧ RootState d ∧
          SmoothSplit d t2.Ca (𝔟 ^ (-(dExp / 4000))) ∧ PassiveDiagLine d t2.Ca ∧
          d.J 0 ≤ (centralCaps t2.Bs 𝔪 𝔟 m.im).2 (dExp * Real.log 𝔟) / 8) := by
  obtain ⟨hCa, hBc, hBs, -, -⟩ := h2
  obtain ⟨m₁, h1⟩ := psj_sizes aE cg Cg haE hAb
  obtain ⟨m₂, h2⟩ := psj_small hAb (8 * t2.Ca) (e := 9 * dExp / 10) (by norm_num [dExp])
  obtain ⟨m₃, h3⟩ := psj_small hAb 64 (e := 3 * dExp / 20) (by norm_num [dExp])
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ _ =>
    ⟨0, max (max m₁ m₂) (max m₃ ((16 * t2.Bc) ^ 4)), ?_⟩⟩⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ ω hω ℰ d
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := h𝔪
  obtain ⟨h𝔪2, h𝔟1, h𝔟𝔪, hY1, hKlo, -, hkn, hks⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY : 0 < m.im := by linarith
  have hK0 : 0 < 𝔪 / m.im := div_pos h𝔪0 hY
  have h𝔪𝔟 := hf.2.2.1
  have hk : StrictMono k := hf.2.2.2.2.2.2.2.2.2.2.1
  have hω1 : ω ∈ startEvent' (l := l) (Ωs := Ωs) E 𝔪 𝔟 cg (((l : ℝ) ^ 2) ^ (-aρ)) t2.Ca Cs t2.Bc
    jmax m g (k 0) := hω.1
  have hmin : min (k 0) n = k 0 := min_eq_left hkn
  obtain ⟨hroot, -, -, -⟩ := rowNode_start (𝔟 := 𝔟) (ρ := ((l : ℝ) ^ 2) ^ (-aρ)) g ℰ k ω hkn hω1.1
  have hRS : RootState (stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g
      (fun (_ : ℕ) (_ : GridSpace (Site l) n Ωs) => (0 : Matrix (Site l) (Site l) ℝ)) k ω 0) :=
    rowBarrier_preRS (fun _ _ => isSymm_zero) hk h𝔪0 hY h𝔟1 0 hroot
  obtain ⟨⟨⟨hnode, -, -⟩, hsm, -, hpass⟩, -⟩ := hω1.1
  obtain ⟨-, -, -, -, -, -, hJ1, hJ2⟩ := hnode _ le_rfl
  have hs0 : 0 < dExp * Real.log 𝔟 := mul_pos (by norm_num [dExp]) (Real.log_pos h𝔟1)
  have hsm := hsm _ le_rfl (by
    rw [trunc_time g (k 0) _ le_rfl, hmin, hks]
    change dExp * Real.log 𝔟 / 2 ≤ _
    linarith)
  simp only at hJ1 hJ2 hsm hpass
  rw [trunc_X g (k 0) (1 / 𝔪) ω _ le_rfl, trunc_time g (k 0) _ le_rfl,
    trunc_root E (1 / 𝔪) _ m g (k 0) ω _ le_rfl, hmin] at hJ1 hJ2 hsm hpass
  have hd : d = _ := stagePreE_zero E 𝔪 𝔟 _ m g ℰ k ω
  rw [stagePreE_zero, ← hd] at hRS
  rw [← hd] at hJ1 hJ2 hsm hpass
  rw [hks] at hJ1 hJ2
  have hdm : d.m = 𝔪 / m.im := by
    rw [hd]
    change 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im
    field_simp
  rw [hdm] at hJ1 hJ2
  have hε := psj_eps hK0 hY1 h𝔟1 h𝔪2 h𝔟𝔪 hKlo (fun h => (hJ1 h).1) (fun h => (hJ2 h).1) hCa
    (h2 𝔪 𝔟 m2 h𝔟0 h𝔪𝔟) m4 hBc (h3 𝔪 𝔟 m3 h𝔟0 h𝔪𝔟)
  refine ⟨hroot, hRS, hsm, fun w hw x => (hpass w hw x).1, ?_⟩
  rw [div_le_iff₀ hK0] at hε
  have hB : 𝔪 / m.im * 𝔟 ^ (-(dExp / 10)) ≤
      (centralCaps t2.Bs 𝔪 𝔟 m.im).2 (dExp * Real.log 𝔟) := by
    change _ ≤ capB t2.Bs (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟)
    have q1 : 0 ≤ 𝔟 ^ (-bjExp) *
        capA (𝔪 / m.im) 𝔟 (dExp * Real.log 𝔟) (dExp * Real.log 𝔟) ^ 4 := by
      unfold capA; positivity
    unfold capB
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    linarith
  linarith

/-! ### The tail at the first join -/

section Tail

/-- The active conjugation (14.15) [wa:active] at the state before the first join, as a line of the
start of the path over every frame. -/
abbrev prop_StartActive : Prop :=
  FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK → 2 ≤ t6.L₁ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      ActiveConjLine d Fam c.𝔟 t6.aac (zetaRamp t6.ζm s s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₁))

/-- The passive conjugation (14.17) [wa:pass4] at the state before the first join, as a line of the
start of the path over every frame. -/
abbrev prop_StartPassive : Prop :=
  FrameGen (fun U => ∀ t2 : Tier2, t2.OK → ∀ Ab : ℝ, 1 ≤ Ab →
    ∀ (B₀ DS aρ CF Cc : ℝ), Step5 B₀ DS aρ CF Cc → ∀ t6 : Tier6, t6.OK → 32 < t6.L₂ →
    StartLineF U Ab B₀ DS aρ CF t2 t6 (fun _ _ _ t8 c Fam d s =>
      PassConjLine d Fam c.𝔪 c.𝔟 t6.ap (zetaRamp t6.ζm s s) t6.bS (capLen c.𝔟 c.s₀ s) t8.C t6.L₂))

/-- The base of the path of Proposition 8 [wa:prop] at the central frame. Every history of the start
event of the frame with the increment test `startPot` lies in `prop_Start`. Before the first join,
for every correction sequence, the root exists and (14.2) [wa:ordinary] and the first line of (14.3)
[wa:spatial] at the rates `a_*` and `a_end` hold. For every per-join family of corrections that is
allowed at the first join on cells of the join geometry, the first join has the outputs `JoinOK`,
the root exists after it, the stopped bundle holds before it relative to the state after it, and
(14.2) [wa:ordinary] and the first line of (14.3) [wa:spatial] at the rate `a_*` hold after it. -/
def prop_StartBody (aE cg Cg Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4)
    (t6 : Tier6) : BodyFn :=
  fun _ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ _ _ g N k Fam =>
    let U := centralFrame aE cg Cg
    let t8 : Tier8 := ⟨Cs, jmax, C, ϑ⟩
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let c := prop_Ctx DS 𝔪 𝔟 l E m g N k (centralCaps t2.Bs 𝔪 𝔟 m.im)
    let Δ := U.delta t8 𝔟 m.im
    let Ord : RespData l → Prop := fun d => Ordinary d (ref0 l c)
      ((ref0 l c).β / (ref0 l c).m) c.s₀ m 𝔟 c.Λ (c.A c.s₀) (c.B c.s₀) t2.CP C Δ
    let Sp : ℝ → RespData l → Prop := fun a d =>
      SpatialFirst d ↑Fam a t6.bS (capLen 𝔟 c.s₀ c.s₀) C
    ∀ ω ∈ U.start Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g (k 0) ↑Fam ∩ startPot 𝔪 g (k 0),
    ω ∈ prop_Start U Ab B₀ DS aρ CF t2 t6 t8 𝔪 𝔟 l E m n Ωs g k ↑Fam c ∧
    (∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      let d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
      (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω 0).isSome ∧ RootState d ∧ Ord d ∧ Sp t6.aS d ∧
        Sp t6.aEnd d) ∧
    ∀ (κ : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κ),
      let d := stagePreE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω 0
      let d' := stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω (k 0)
      CellGeom d (a.cell 0) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) 0 ω d →
      JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀ d d' (stageCorrE' a 0 ω) c.s₀ ∧
        (stageRootE E 𝔪 𝔟 ρ m g (stageCorrE' a) k ω (k 0)).isSome ∧ RootState d' ∧
        prop_Prov t2 t4 t6 t8 c Δ ↑Fam Mo d' c.s₀ d c.s₀ ∧ Ord d' ∧ Sp t6.aS d'

/-- A tail read at a smaller constant `C₁` and the rate `2ϑ`: the constants leave the room
`(√C₁ + 1)² ≤ C`, `M ≤ C` and `2ϑ ≤ b_j`. -/
private theorem psj_room {U : UnitFrame} {Ab B₀ CF L₀s : ℝ} {X : BodyFn}
    (h : AsmTail U Ab B₀ CF L₀s X) (M : ℝ) :
    AsmTail U Ab B₀ CF L₀s (fun L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam =>
      ∃ C₁ : ℝ, 1 ≤ C₁ ∧ (Real.sqrt C₁ + 1) ^ 2 ≤ C ∧ M ≤ C ∧ 0 < ϑ ∧ 2 * ϑ ≤ bjExp ∧
        X L₀ Cs jmax C₁ (2 * ϑ) 𝔪 𝔟 l E m n Ωs P g N k Fam) := by
  obtain ⟨j, h⟩ := h
  refine ⟨j, fun L₀ hL Cs jmax hCs hj => ?_⟩
  obtain ⟨C₀, ϑ₀, hC₀, hϑ₀, h⟩ := h L₀ hL Cs jmax hCs hj
  have hb : 0 < bjExp := by norm_num [bjExp]
  refine ⟨max ((Real.sqrt (max C₀ 1) + 1) ^ 2) M, min (ϑ₀ / 2) (bjExp / 2),
    lt_max_of_lt_left (by positivity), lt_min (by linarith) (by linarith), fun C ϑ hok => ?_⟩
  obtain ⟨-, -, hC, hϑ, hϑ'⟩ := hok
  simp only at hC hϑ hϑ'
  have e1 := hϑ'.trans (min_le_left _ _)
  have e2 := hϑ'.trans (min_le_right _ _)
  obtain ⟨Ag, 𝔪₀, h⟩ := h (max C₀ 1) (2 * ϑ)
    ⟨hCs, hj, le_max_left _ _, by simp only; linarith, by simp only; linarith⟩
  exact ⟨Ag, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam hF =>
    ⟨max C₀ 1, le_max_right _ _, (le_max_left _ _).trans hC, (le_max_right _ _).trans hC, hϑ,
      by linarith, h 𝔪 𝔟 h𝔪 l E m n Ωs P g N k hf Fam hF⟩⟩

/-- The family of (14.3) [wa:spatial] consists of `1`-Lipschitz functions. -/
private theorem psj_fam (U : UnitFrame) (Ab B₀ CF L₀s : ℝ) :
    AsmTail U Ab B₀ CF L₀s (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Fam =>
      ∀ F ∈ Fam, LipOne F) :=
  ⟨0, fun _ _ _ _ _ _ => ⟨1, 1, one_pos, one_pos, fun _ _ _ => ⟨0, 0, by
    intro 𝔪 𝔟 _ l _ E m n Ωs _ P _ g N k _ Fam hF
    exact hF.1⟩⟩⟩

/-- The first line of (14.3) [wa:spatial] at a larger constant. -/
private theorem psj_spatial_mono {d : RespData l} {Fam : Set (Site l → ℝ)} {a b R C C' : ℝ}
    (hC : 0 ≤ C) (hCC : C ≤ C') (h : SpatialFirst d Fam a b R C) : SpatialFirst d Fam a b R C' :=
  ⟨fun x => (h.1 x).trans hCC, fun w hw F hF σ hσ => psj_op_mono hC hCC (h.2 w hw F hF σ hσ)⟩

/-- Proposition 9 [co:jump] at the first join of the central frame, as a tail. -/
private theorem psj_join (aE cg Cg : ℝ) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF aρ : ℝ) {Cc : ℝ}
    (hCc : 0 < Cc) {t6 : Tier6} (h6 : t6.OK) {Cp : ℝ} (hCp : 0 < Cp) :
    AsmTail (centralFrame aE cg Cg) Ab B₀ CF t6.L₀s
      (fun _ _ _ C _ 𝔪 𝔟 l _ E m n Ωs _ _ _ g _ k _ =>
      ∀ (κ : Type) (a : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs)
        (d₀ : RespData l) (c₀ s B : ℝ) (A : ℝ → ℝ),
        let d := stagePreE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω 0
        0 < m.im → (stagePreRootE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω 0).isSome →
        0 < A s → JumpHyp d d₀ c₀ s 𝔪 𝔟 (A s) B C t6.aEnd t6.bS (capLen 𝔟 s s) →
        LocalPoinc d Cp → CellGeom d (a.cell 0) Cc → a.AllowedAt' (𝔟 ^ (-bcExp)) 0 ω d →
        JoinOK 𝔟 Ab t6.aEnd t6.bS A s d
          (stageDataE E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) m g (stageCorrE' a) k ω (k 0))
          (stageCorrE' a 0 ω) s) := by
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨𝔪₀, h⟩ := prop_asm_joinOK_jump C t6.aEnd t6.bS (B₀ + 1) Ab Cc Cp
    (one_pos.trans_le hok.2.2.1) (h6.1.trans h6.2.1) h6.2.2.1 h6.2.2.2.1 hAb hCc hCp
  refine ⟨0, 𝔪₀, fun 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _ κ a ω d₀ c₀ s B A => ?_⟩
  intro d hY hroot hA hJ hP hcell hall
  obtain ⟨f1, f2, f3, f4, -, f6, -, -, -, -, f11⟩ := hf
  exact h 𝔪 𝔟 h𝔪 f1 f2 f3 l f4 f6 n Ωs E _ m g k κ a hY f11.1 ω 0 d₀ c₀ s s B A hroot le_rfl hA hJ
    hP hcell hall

/-- The deterministic relations at the first join of the central frame for all large `𝔪`. -/
private theorem psj_scale (aE cg Cg : ℝ) (haE : 0 < aE) {Ab : ℝ} (hAb : 1 ≤ Ab) (B₀ CF L₀s 𝔟₀ : ℝ) :
    AsmTail (centralFrame aE cg Cg) Ab B₀ CF L₀s
      (fun _ Cs jmax C ϑ 𝔪 𝔟 l _ _ m _ _ _ _ _ g N k _ =>
      (1 < 𝔟 ∧ 0 < 𝔪 ∧ 0 < m.im ∧ 0 ≤ Real.log 𝔪 ∧ StrictMono k ∧
        gridTime g (k 0) = dExp * Real.log 𝔟 ∧ Real.log l ≤ (B₀ + 1) * Real.log 𝔪 ∧ 𝔟₀ ≤ 𝔟) ∧
      (𝔟 ^ (-bjExp) ≤ 1 / 10 ∧ 3 * 𝔟 ^ (-ϑ) ≤ 1 ∧
        9 / 4 * (𝔟 ^ (-(dExp / 4000)) + 𝔟 ^ (-bjExp)) ≤ 𝔟 ^ (-(dExp / 10000)) ∧
        𝔟 ^ (-(dExp / 10000)) ≤ 1 / 4 ∧
        (centralFrame aE cg Cg).delta ⟨Cs, jmax, C, ϑ⟩ 𝔟 m.im ≤ 1 / 2) ∧
      dExp * Real.log 𝔟 < 30 * Real.log 𝔪 ∧
      30 * Real.log 𝔪 ≤ firstStart g k N (30 * Real.log 𝔪) ∧
      31 * Real.log 𝔪 ≤ firstStart g k N (31 * Real.log 𝔪)) := by
  obtain ⟨m₁, h1⟩ := psj_sizes aE cg Cg haE hAb
  obtain ⟨m₂, h2⟩ := psj_large hAb 𝔟₀
  obtain ⟨m₃, h3⟩ := psj_small hAb 10 (e := bjExp) (by norm_num [bjExp])
  obtain ⟨m₄, h4⟩ := psj_small hAb (9 / 2) (e := dExp / 4000 - dExp / 10000) (by norm_num [dExp])
  obtain ⟨m₅, h5⟩ := psj_small hAb 4 (e := dExp / 10000) (by norm_num [dExp])
  refine ⟨0, fun L₀ _ Cs jmax _ _ => ⟨1, 1, one_pos, one_pos, fun C ϑ hok => ?_⟩⟩
  obtain ⟨-, -, hC, hϑ, -⟩ := hok
  obtain ⟨m₆, h6⟩ := psj_small hAb 3 hϑ
  obtain ⟨m₇, h7⟩ := centralFrame_delta aE cg Cg haE ⟨Cs, jmax, C, ϑ⟩ hϑ (one_pos.trans_le hC)
    (1 / 2) (by norm_num) Ab
  refine ⟨0, max (max (max m₁ m₂) (max m₃ m₄)) (max m₅ (max m₆ m₇)), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf Fam _
  simp only [max_le_iff] at h𝔪
  obtain ⟨⟨⟨m1, m2⟩, m3, m4⟩, m5, m6, m7⟩ := h𝔪
  obtain ⟨h𝔪2, h𝔟1, h𝔟𝔪, hY1, -, -, -, hks⟩ := h1 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m1 hf
  have hD := (h7 B₀ L₀ 0 𝔪 𝔟 l E m n g N k m7 hf).2
  obtain ⟨f1, -, f3, -, f5, f6, -, -, -, -, f11⟩ := hf
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hΛ : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  have hlb : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    rw [← Real.log_rpow h𝔪0]
    exact Real.log_le_log h𝔟0 h𝔟𝔪
  have hl0 : 0 < (l : ℝ) := lt_of_lt_of_le (by positivity) f5
  have e3 := h3 𝔪 𝔟 m3 h𝔟0 f3
  have e5 := h5 𝔪 𝔟 m5 h𝔟0 f3
  refine ⟨⟨h𝔟1, h𝔪0, by linarith, hΛ.le, f11.1, hks, ?_, h2 𝔪 𝔟 m2 h𝔟0 f3⟩,
    ⟨by linarith, h6 𝔪 𝔟 m6 h𝔟0 f3, ?_, by linarith, hD⟩, ?_, rowExpStart_firstStart g k N ?_,
    rowExpStart_firstStart g k N ?_⟩
  · rw [← Real.log_rpow h𝔪0]
    exact Real.log_le_log hl0 f6
  · have q1 : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(dExp / 4000)) :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp, bjExp])
    have q2 : 𝔟 ^ (-(dExp / 4000)) =
        𝔟 ^ (-(dExp / 4000 - dExp / 10000)) * 𝔟 ^ (-(dExp / 10000)) := by
      rw [← Real.rpow_add h𝔟0]; congr 1; ring
    have q3 := mul_le_mul_of_nonneg_right (h4 𝔪 𝔟 m4 h𝔟0 f3)
      (Real.rpow_nonneg h𝔟0.le (-(dExp / 10000)))
    rw [q2] at q1 ⊢
    linarith
  · have : dExp * Real.log 𝔟 ≤ dExp * (2 * Real.log 𝔪) :=
      mul_le_mul_of_nonneg_left hlb (by norm_num [dExp])
    norm_num [dExp] at this ⊢
    linarith
  · rw [f11.2.2.2.1]; linarith
  · rw [f11.2.2.2.1]; linarith

set_option maxHeartbeats 1000000 in
-- all tails at the first join are combined and their bodies unfolded in one proof
/-- The base of the path of Proposition 8 [wa:prop] at the central frame: `prop_StartBody` holds for
all large `𝔪`, for `C_P` above a constant of the start constant `C_a`, `C_pass ≥ C_a` and the rate
`a_* ≤ a_endκ_w/(1600A_b)` of (15.5) [co:weighted]. The two conjugated lines (14.15) [wa:active] and
(14.17) [wa:pass4] at the state before the first join are the hypotheses `hactive`, `hpassive`. -/
theorem prop_start_tail (hactive : prop_StartActive) (hpassive : prop_StartPassive)
    (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) (Ca : ℝ) (hCa : 0 < Ca) :
    ∃ CPs : ℝ, 0 < CPs ∧
    ∀ (Ab B₀ DS aρ CF Cc : ℝ) (Mo : ℕ) (t2 : Tier2) (t4 : Tier4) (t6 : Tier6), 1 ≤ Ab →
      Step5 B₀ DS aρ CF Cc → t2.OK → t4.OK → t6.OK → t2.Ca = Ca → Ca ≤ t2.Cpass → CPs ≤ t2.CP →
      t6.aS ≤ t6.aEnd * kwExp / (1600 * Ab) → 2 ≤ t6.L₁ → 32 < t6.L₂ →
      AsmTail (centralFrame aE cg Cg) Ab B₀ CF t6.L₀s
        (prop_StartBody aE cg Cg Ab B₀ DS aρ CF Cc Mo t2 t4 t6) := by
  obtain ⟨CP₀, hCP₀, hord⟩ := start_ordinary aE cg Cg haE hcg hCg Ca hCa
  obtain ⟨Cb, hCb, hjoin⟩ := prop_start_join
  obtain ⟨CP₁, hCP₁⟩ : ∃ CP₁ : ℝ, CP₁ = max CP₀ Ca := ⟨_, rfl⟩
  have h01 : CP₀ ≤ CP₁ := hCP₁ ▸ le_max_left _ _
  have ha1 : Ca ≤ CP₁ := hCP₁ ▸ le_max_right _ _
  refine ⟨3 * CP₁ + 1, by linarith, ?_⟩
  intro Ab B₀ DS aρ CF Cc Mo t2 t4 t6 hAb h5 h2 h4 h6 hCat hpassC hCP hrate hL₁ hL₂
  have hOK := centralFrame_ok aE cg Cg haE hcg hCg
  have hU := centralFrame_meshMono aE cg Cg
  have c7 : (0 : ℝ) < 1 / 7 := by norm_num
  have cf0 : 0 < cg / 7 := by positivity
  have cF0 : 0 < Real.pi ^ 2 * Cg := by positivity
  -- the two auxiliary tiers: `C_P` with room, and the pair of rates `a_*/2 < a_*`
  obtain ⟨t2r, ht2r⟩ : ∃ t : Tier2, t = ⟨t2.Ca, t2.Bc, t2.Bs, CP₁, t2.Ca⟩ := ⟨_, rfl⟩
  obtain ⟨t6r, ht6r⟩ : ∃ t : Tier6, t = { t6 with aS := t6.aS / 2, aEnd := t6.aS } := ⟨_, rfl⟩
  have h2r : t2r.OK := by
    rw [ht2r]
    exact ⟨h2.1, h2.2.1, h2.2.2.1, h2.1, by simp only; rw [hCat]; exact ha1⟩
  have h6r : t6r.OK := by
    obtain ⟨a1, -, a3⟩ := h6
    rw [ht6r]
    exact ⟨half_pos a1, half_lt_self a1, a3⟩
  -- the lines with room
  have ord₁ := hord Ab B₀ DS aρ CF Cc t2r t6 hAb h5 h2r h6 (by rw [ht2r]; exact hCat)
    (by rw [ht2r]; exact h01)
  have cap₁ := AsmTail.mono (prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2r)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.1
  have ord₁r := hord Ab B₀ DS aρ CF Cc t2r t6r hAb h5 h2r h6r (by rw [ht2r]; exact hCat)
    (by rw [ht2r]; exact h01)
  have sp₁ := StartAt.of_lineF hU (t6 := t6r) (by rw [ht6r]; exact cap₁) ord₁r
    (start_spatial _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK t2r h2r Ab hAb B₀ DS aρ CF Cc h5 t6r h6r)
  have mar := start_M1 aE cg Cg haE hcg hCg Ab B₀ DS aρ CF Cc t2 t6 hAb h5 h2 h6
  have ev := psj_event aE cg Cg haE hAb B₀ DS aρ CF h2 t6
  have sp₁' : StartAt (centralFrame aE cg Cg) centralCaps Ab B₀ DS aρ CF t2 t6
      (fun _ _ _ t8 c Fam d s => SpatialFirst d Fam t6.aS t6.bS (capLen c.𝔟 c.s₀ s) t8.C) := by
    subst ht2r ht6r
    exact sp₁
  have ord₁' : StartAt (centralFrame aE cg Cg) centralCaps Ab B₀ DS aρ CF t2 t6 (ordLine CP₁) := by
    subst ht2r
    exact ord₁
  clear sp₁ ord₁ ord₁r cap₁
  have low := psj_room (AsmTail.and hU ord₁' sp₁') (max 1 (Cb * (B₀ + 1)))
  -- the lines at the constants of the tiers
  have caps := prop_start_caps aE cg Cg haE hAb B₀ CF t6.L₀s h2
  have cap := AsmTail.mono caps fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h.1
  have ord := hord Ab B₀ DS aρ CF Cc t2 t6 hAb h5 h2 h6 hCat (by linarith)
  have lin : ∀ {Line : Line0},
      StartLineF (centralFrame aE cg Cg) Ab B₀ DS aρ CF t2 t6 Line →
      StartAt (centralFrame aE cg Cg) centralCaps Ab B₀ DS aρ CF t2 t6 Line :=
    fun h => StartAt.of_lineF hU cap ord h
  have spE := lin (start_spatial _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6)
  have row := lin (start_row _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6)
  have dis := lin (start_displ _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6 t4.n₀ t4.K₀ h4.1 h4.2.1)
  have jh := lin (start_jumpHyp _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6)
  obtain ⟨Cp, hCp, hpo⟩ := start_poinc _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK
  have po := lin (hpo t2 h2 Ab hAb B₀ DS aρ CF Cc h5 t6 h6)
  have act := lin (hactive _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6 hL₁)
  have pas := lin (hpassive _ _ _ _ _ _ c7 one_pos cf0 cF0 hcg hOK t2 h2 Ab hAb B₀ DS aρ CF Cc
    h5 t6 h6 hL₂)
  obtain ⟨𝔟₀, hfix⟩ := start_fixed 2 one_le_two
  have jn := psj_join aE cg Cg hAb B₀ CF aρ h5.2.2.2.2 h6 hCp
  have sc := psj_scale aE cg Cg haE hAb B₀ CF t6.L₀s 𝔟₀
  have all := AsmTail.and hU (AsmTail.and hU (AsmTail.and hU low ev) (AsmTail.and hU mar caps))
    (AsmTail.and hU (AsmTail.and hU (AsmTail.and hU ord spE) (AsmTail.and hU row dis))
      (AsmTail.and hU (AsmTail.and hU jh po) (AsmTail.and hU (AsmTail.and hU act pas)
        (AsmTail.and hU jn sc))))
  clear low ev mar caps ord spE row dis jh po act pas jn sc cap lin hpo
  refine AsmTail.mono (AsmTail.and hU all (psj_fam _ _ _ _ _)) ?_
  rintro L₀ Cs jmax C ϑ 𝔪 𝔟 l _ E m n Ωs _ P _ g N k Fam
    ⟨⟨⟨⟨⟨C₁, hC₁, hroom, hM, hϑ, hϑ2, ord₁, sp₁⟩, ev⟩, mar, caps⟩, ⟨⟨ord, spE⟩, row, dis⟩,
      ⟨jh, po⟩, ⟨act, pas⟩, jn, ⟨h𝔟, h𝔪, hY, hΛ, hk, hks, hlog, hb₀⟩,
      ⟨n1, n2, n3, n4, n5⟩, n6, n7, n8⟩, hFam⟩
  unfold prop_StartBody
  intro U t8 ρ c Δ Ord Sp ω hω
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hs₀ : c.s₀ = gridTime g (k 0) := hks.symm
  have hA0 : 0 < c.A c.s₀ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos h𝔟0 _) (caps.1.2.1 (dExp * Real.log 𝔟) le_rfl).1
  have hCC : C₁ ≤ C := by nlinarith [Real.sq_sqrt (zero_le_one.trans hC₁), Real.sqrt_nonneg C₁]
  -- the state before the first join, for every correction sequence
  have hpre : ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
      let d := stagePreE E 𝔪 𝔟 ρ m g ℰ k ω 0
      Ord d ∧ Sp t6.aEnd d ∧ prop_PreFacts d (ref0 l c) ((ref0 l c).β / (ref0 l c).m) c.s₀ m 𝔟 c.Λ
        (c.A c.s₀) (c.B c.s₀) CP₁ C₁ (U.delta ⟨Cs, jmax, C₁, 2 * ϑ⟩ 𝔟 m.im) t2.Ca t6.aS t6.bS
        (capLen 𝔟 c.s₀ c.s₀) ↑Fam := by
    intro ℰ d
    have q1 := ord ω hω ℰ
    have q2 := spE ω hω ℰ
    have q3 := ord₁ ω hω ℰ
    have q4 := sp₁ ω hω ℰ
    obtain ⟨-, e2, e3, -, e5⟩ := ev ω hω ℰ
    simp only [hks] at q1 q2 q3 q4
    refine ⟨q1, q2, e2, q3, e3, e5, ?_, q4⟩
    have hQ : (0 : ℝ) ≤ 1 / 2 * c.A c.s₀ ^ 2 := by positivity
    rw [fixed_C_iff e2 hQ, mul_div_assoc]
    exact ((fixed_ratio_iff e2 e2 hQ h𝔟0.le).1 (mar ω hω ℰ)).1
  refine ⟨⟨hω, mar ω hω _⟩, fun ℰ => ?_, ?_⟩
  · obtain ⟨q1, q2, q3⟩ := hpre ℰ
    exact ⟨(ev ω hω ℰ).1, (ev ω hω ℰ).2.1, q1, psj_spatial_mono (by linarith) hCC q3.spatial, q2⟩
  intro κ a d d' hcell hall
  obtain ⟨q1, q2, q3⟩ := hpre (stageCorrE' a)
  obtain ⟨hroot, hRS, -, hpd, -⟩ := ev ω hω (stageCorrE' a)
  have hsym : ∀ j ω, (stageCorrE' a j ω).IsSymm := stageCorrE'_isSymm a
  have hJH := jh ω hω (stageCorrE' a)
  have hPo := po ω hω (stageCorrE' a)
  have hrow := row ω hω (stageCorrE' a)
  have hdis := dis ω hω (stageCorrE' a)
  have hact := act ω hω (stageCorrE' a)
  have hpas := pas ω hω (stageCorrE' a)
  simp only [hks] at hJH hrow hdis hact hpas
  have hJ : JoinOK 𝔟 Ab t6.aEnd t6.bS c.A c.s₀ d d' (stageCorrE' a 0 ω) c.s₀ :=
    jn κ a ω _ _ _ _ c.A hY hroot hA0 (hJH q2) hPo hcell hall
  obtain ⟨r1, r2, r3, r4⟩ := prop_start_root hsym hk h𝔪 hY h𝔟 hroot hRS hJ.1
  -- the errors with room
  have hYp : 0 < m.im ^ (-(0.15 : ℝ)) := Real.rpow_pos_of_pos hY _
  have hb1 : 0 < 𝔟 ^ (-ϑ) := Real.rpow_pos_of_pos h𝔟0 _
  have hb2 : 𝔟 ^ (-(2 * ϑ)) = 𝔟 ^ (-ϑ) * 𝔟 ^ (-ϑ) := by
    rw [← Real.rpow_add h𝔟0]; congr 1; ring
  have hb3 : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(2 * ϑ)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟.le (neg_le_neg hϑ2)
  have hΔ₁ : 0 ≤ U.delta ⟨Cs, jmax, C₁, 2 * ϑ⟩ 𝔟 m.im := by
    change 0 ≤ C₁ * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-(2 * ϑ))
    have := mul_pos (one_pos.trans_le hC₁) hYp
    have := Real.rpow_pos_of_pos h𝔟0 (-(2 * ϑ))
    linarith
  have hΔ : U.delta ⟨Cs, jmax, C₁, 2 * ϑ⟩ 𝔟 m.im + 2 * 𝔟 ^ (-bjExp) ≤ Δ := by
    change C₁ * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-(2 * ϑ)) + 2 * 𝔟 ^ (-bjExp) ≤
      C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ)
    have e1 := mul_le_mul_of_nonneg_right hCC hYp.le
    have e2 := mul_le_mul_of_nonneg_right n2 hb1.le
    linarith
  have hafter := hjoin l d d' (ref0 l c) _ c.s₀ c.s₀ m 𝔟 Ab B₀ c.Λ c.A (c.B c.s₀) CP₁ C₁ _ t2.Ca
    t2.CP C Δ t6.aS t6.aEnd t6.bS ↑Fam _ q3 r2 r3 r4 hJ hFam hY h𝔟 hA0
    (caps.1.2.1 (dExp * Real.log 𝔟) le_rfl).2.1 hΛ (by linarith [h5.1]) hlog (by linarith) h2.1.le
    h6.1.le hrate n1 hΔ₁ hΔ n5 n3 n4 (by linarith) (by linarith) ((le_max_right _ _).trans hM)
    (by linarith) hroom
  have hy : ∀ x, (2 : ℝ)⁻¹ ≤ d.y x := fun x => by
    have := (abs_le.1 (rowNode_y hY q1.1 x)).1
    have h5' : Δ ≤ 1 / 2 := n5
    norm_num
    linarith
  have hfl := hfix l 𝔟 hb₀ d d' Ab t6.aEnd t6.bS c.s₀ c.s₀ (c.A c.s₀ ^ 2) c.vlo c.vhi c.A _ hRS r2
    r3 r4 hy (sq_nonneg _) (mar ω hω _) hJ
  refine ⟨hJ, r1, r2, ⟨q1, psj_spatial_mono (by linarith) hCC q3.spatial, fun h => ?_,
    fun w hw x => (hpd w hw x).trans (by linarith), hfl, hdis, hrow, hact, hpas, fun h => ?_,
    fun h => ?_⟩, hafter⟩
  · exact absurd (show 31 * Real.log 𝔪 ≤ dExp * Real.log 𝔟 from h) (by linarith)
  · exact absurd (n7.trans (show _ ≤ dExp * Real.log 𝔟 from h)) (by linarith)
  · exact absurd (n8.trans (show _ ≤ dExp * Real.log 𝔟 from h)) (by linarith)

end Tail

end Anderson2D.Stage
