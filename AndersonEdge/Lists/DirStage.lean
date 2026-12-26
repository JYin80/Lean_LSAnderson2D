module

public import AndersonEdge.Lists.DirStep
public import AndersonEdge.Lists.ListStep
public import AndersonEdge.Stage.ProcessRoot
public import Anderson2D.WarmEnd.StageDir

/-!
# The direction test on one terminal stage (§20.2 [sub:closure-4])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.CommonJump Anderson2D.Return Anderson2D.RLists Anderson2D.Warm

noncomputable section

namespace AndersonEdge

open Anderson2D.Stage hiding baseData
/-- The test (20.4) [eq:L5] of §20.2 on one terminal stage, for one source: a source of at most
`u𝔟^{−9·10^{−6}}` directions with the uniform fourth bound `f ≤ 𝔟^α/2` at the stage start fails the
damped fourth bound on states of the terminal interval with conditional probability at most
`exp(−c(u/Y)𝔟^{−4α})`, `Y = Im m`. The net of the unit sphere is included, the lists are not. -/
def EdgeDirStmt : Prop :=
  ∀ Cst : ℝ, 1 ≤ Cst → ∃ Cdir : ℝ, 1 ≤ Cdir ∧
  ∀ c₀ C₀ Ab B₀ aρ L₀ : ℝ, 0 < c₀ → 0 < C₀ → 1 ≤ Ab → 31 ≤ B₀ → 19 ≤ aρ → 1 ≤ L₀ →
  ∃ c Ag u₀ : ℝ, 0 < c ∧ ∀ u γ 𝔟 : ℝ, u₀ ≤ u →
  ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
    [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ), |E| ≤ 4 →
  BasePt Ab B₀ u γ 𝔟 l E m → RootPt c₀ C₀ u m → g.MeshCond ((l : ℝ) ^ 2) Ag →
  IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log u) N k →
  ∀ (κ : Type) (cr : StageCorr' l (GridSpace (Site l) n Ωs) κ),
  (∀ j i, Measurable[gridPast (k j)] (fun ω => cr.Φ j ω i)) →
  (∀ j i, Measurable[gridPast (k j)] (fun ω => cr.V j ω i)) →
  ∀ (kk j : ℕ) (q : GridSpace (Site l) n Ωs → Src l kk) (f : ℝ)
    (Hist : Set (GridSpace (Site l) n Ωs)), 1 ≤ kk → (kk : ℝ) ≤ u * 𝔟 ^ (-(9e-6 : ℝ)) →
  j < N → Measurable[gridPast (k j)] q → 0 ≤ f → f ≤ 𝔟 ^ alExp / 2 →
  MeasurableSet[gridPast (k j)] Hist →
  let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
  let r := k (j + 1) - k j
  let ds : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i =>
    edgeDs E u γ 𝔟 ρ m g (stageCorrE' cr) k ω j i
  (∀ ω ∈ Hist, IsOrthProj (q ω).2 ∧ (q ω).1 * (q ω).2 = (q ω).1 ∧
    srcGram (ds ω 0) (q ω).1 = (q ω).2 ∧ DirFourth (ds ω 0) f (q ω) ∧
    ∀ v : Fin kk → ℝ, ∑ x, ((q ω).1 *ᵥ v) x ^ 2 ≤ u * ∑ i, v i ^ 2) →
  Return.JointFailureBound (gridMeasure P) (gridPast (k j))
    (Hist ∩ {ω | (∀ i ≤ r, EdgeEndState (ds ω i) Cst (2 * B₀ + 1) u 𝔟) ∧
      ¬ dirTest 𝔟 Cdir f (ds ω) (fun i => gridTime g (k j + i) - gridTime g (k j)) (q ω) r})
    (Real.exp (-(c * (u / m.im) * 𝔟 ^ (-(4 * alExp)))))

/-! ### From a net to the sphere -/

section Net

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- A homogeneous continuous function whose bound `s` improves to `A + θs` on the unit ball is at
most `A/(1 − θ)` there. -/
private theorem dirStage_sup {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (f : V → ℝ) (hf : Continuous f) (k : ℕ) (hk : k ≠ 0)
    (hom : ∀ (t : ℝ) x, f (t • x) = t ^ k * f x) (A θ : ℝ) (hθ : θ < 1)
    (h : ∀ s, 0 ≤ s → (∀ x, |f x| ≤ s * ‖x‖ ^ k) → ∀ x, ‖x‖ ≤ 1 → |f x| ≤ A + θ * s) (x : V) :
    |f x| ≤ A / (1 - θ) * ‖x‖ ^ k := by
  have : ProperSpace V := FiniteDimensional.proper ℝ V
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_closedBall (0 : V) 1).exists_isMaxOn
    ⟨0, by simp⟩ hf.abs.continuousOn
  rw [mem_closedBall_zero_iff] at hx₀
  have hM : ∀ x, |f x| ≤ |f x₀| * ‖x‖ ^ k := by
    intro x
    by_cases hx : x = 0
    · have h0 : f x = 0 := by
        have := hom 0 x
        rw [zero_smul, zero_pow hk, zero_mul] at this
        rw [hx, this]
      rw [h0, abs_zero]
      positivity
    · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      have h1 : |f (‖x‖⁻¹ • x)| ≤ |f x₀| := hmax (by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      have h2 : f x = ‖x‖ ^ k * f (‖x‖⁻¹ • x) := by
        rw [← hom, smul_smul, mul_inv_cancel₀ hn, one_smul]
      rw [h2, abs_mul, abs_of_nonneg (pow_nonneg (norm_nonneg _) _), mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have h1 := h _ (abs_nonneg _) hM x₀ hx₀
  have h2 : |f x₀| ≤ A / (1 - θ) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  exact (hM x).trans (mul_le_mul_of_nonneg_right h2 (by positivity))

/-- A net of the unit ball of `ℝ^m` of mesh `δ` inside the ball, with at most `(6/δ)^m` points. -/
private theorem dirStage_netE (m : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ N : Finset (EuclideanSpace ℝ (Fin m)), (N.card : ℝ) ≤ (6 / δ) ^ m ∧ (∀ y ∈ N, ‖y‖ ≤ 1) ∧
      ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ := by
  classical
  obtain ⟨N, h1, h2⟩ := TwoGauss.exists_ball_net (E := EuclideanSpace ℝ (Fin m)) 1 (δ / 2)
    (by positivity) (by linarith)
  rw [finrank_euclideanSpace_fin] at h1
  obtain ⟨φ, hφ⟩ : ∃ φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m), ∀ y, ‖φ y‖ ≤ 1 ∧
      ((∃ x, ‖x‖ ≤ 1 ∧ ‖x - y‖ ≤ δ / 2) → ‖φ y - y‖ ≤ δ / 2) := by
    refine ⟨fun y => if h : ∃ x, ‖x‖ ≤ 1 ∧ ‖x - y‖ ≤ δ / 2 then h.choose else 0, fun y => ?_⟩
    by_cases h : ∃ x, ‖x‖ ≤ 1 ∧ ‖x - y‖ ≤ δ / 2
    · simp only [h, dite_true]
      exact ⟨h.choose_spec.1, fun _ => h.choose_spec.2⟩
    · simp only [h, dite_false, norm_zero]
      exact ⟨zero_le_one, fun h' => h'.elim⟩
  refine ⟨N.image φ, ?_, fun y hy => ?_, fun x hx => ?_⟩
  · refine le_trans (by exact_mod_cast Finset.card_image_le) (h1.trans_eq ?_)
    congr 1
    field_simp
    norm_num
  · obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hy
    exact (hφ z).1
  · obtain ⟨y, hy, hxy⟩ := h2 x hx
    refine ⟨φ y, Finset.mem_image_of_mem _ hy, ?_⟩
    have h3 := (hφ y).2 ⟨x, hx, hxy⟩
    have h4 := norm_sub_le (x - y) (φ y - y)
    rw [sub_sub_sub_cancel_right] at h4
    linarith

/-- `(p + q)⁴ ≤ (1 + δ)³p⁴ + (1 + 1/δ)³q⁴`. -/
private theorem dirStage_four {p q δ : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hδ : 0 < δ) :
    (p + q) ^ 4 ≤ (1 + δ) ^ 3 * p ^ 4 + (1 + 1 / δ) ^ 3 * q ^ 4 := by
  have hc : ConvexOn ℝ (Set.Ici 0) fun x : ℝ => x ^ 4 := convexOn_pow 4
  have h := hc.2 (Set.mem_Ici.2 (show 0 ≤ (1 + δ) * p by positivity))
    (Set.mem_Ici.2 (show 0 ≤ (1 + 1 / δ) * q by positivity))
    (show (0 : ℝ) ≤ 1 / (1 + δ) by positivity) (show (0 : ℝ) ≤ δ / (1 + δ) by positivity)
    (by field_simp)
  simp only [smul_eq_mul] at h
  have e : 1 / (1 + δ) * ((1 + δ) * p) + δ / (1 + δ) * ((1 + 1 / δ) * q) = p + q := by
    field_simp
    ring
  rw [e] at h
  refine h.trans_eq ?_
  field_simp
  ring

variable {m : ℕ}

/-- A quadratic form on `ℝ^m` with `|q| ≤ a` on a net of mesh `δ ≤ 1/20` in the unit ball has
`|q(x)| ≤ 1.5a|x|²`. -/
private theorem dirStage_quad {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (N : Finset (EuclideanSpace ℝ (Fin m))) (hN1 : ∀ y ∈ N, ‖y‖ ≤ 1)
    (hN : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ)
    (q : EuclideanSpace ℝ (Fin m) → ℝ) (b : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ)
    (hq : Continuous q)
    (hqb : ∀ (s t : ℝ) x y, q (s • x + t • y) = s ^ 2 * q x + 2 * s * t * b x y + t ^ 2 * q y)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ e ∈ N, |q e| ≤ a) (x : EuclideanSpace ℝ (Fin m)) :
    |q x| ≤ 1.5 * a * ‖x‖ ^ 2 := by
  have hom : ∀ (t : ℝ) x, q (t • x) = t ^ 2 * q x := fun t x => by
    have := hqb t 0 x x
    rw [zero_smul, add_zero] at this
    rw [this]
    ring
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt δ := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hu]; exact Real.sqrt_pos.2 hδ
  have hu2 : u ^ 2 = δ := by rw [hu]; exact Real.sq_sqrt hδ.le
  refine (dirStage_sup q hq 2 two_ne_zero hom a (3 * δ) (by linarith) (fun s hs hsq x hx => ?_)
    x).trans ?_
  · obtain ⟨e, heN, he⟩ := hN x hx
    obtain ⟨y, hy⟩ : ∃ y, y = x - e := ⟨_, rfl⟩
    rw [← hy] at he
    have hxe : x = (1 : ℝ) • e + (1 : ℝ) • y := by rw [hy]; simp
    have h1 := hqb 1 1 e y
    rw [← hxe] at h1
    have h2 := hqb u u⁻¹ e y
    have h3 := hqb u (-u⁻¹) e y
    have h4 := hsq (u • e + u⁻¹ • y)
    have h5 := hsq (u • e + (-u⁻¹) • y)
    have h6 : ‖u • e + u⁻¹ • y‖ ^ 2 + ‖u • e + (-u⁻¹) • y‖ ^ 2 =
        2 * (δ * ‖e‖ ^ 2 + δ⁻¹ * ‖y‖ ^ 2) := by
      have := parallelogram_law_with_norm ℝ (u • e) (u⁻¹ • y)
      rw [neg_smul, ← sub_eq_add_neg]
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hu0.le, Real.norm_of_nonneg
        (inv_nonneg.2 hu0.le)] at this
      have e1 : (u⁻¹ * ‖y‖) ^ 2 = δ⁻¹ * ‖y‖ ^ 2 := by rw [← hu2]; field_simp
      have e2 : (u * ‖e‖) ^ 2 = δ * ‖e‖ ^ 2 := by rw [← hu2]; ring
      rwa [e1, e2] at this
    have huu : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0.ne'
    have hyq := hsq y
    have heq := h e heN
    have he2 : ‖e‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hN1 e heN)
    have hy2 : ‖y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he 2
    have hy3 : δ⁻¹ * ‖y‖ ^ 2 ≤ δ := by
      rw [inv_mul_le_iff₀ hδ]
      linarith
    have hy4 : δ ^ 2 ≤ δ := by nlinarith
    have k1 : s * (‖u • e + u⁻¹ • y‖ ^ 2 + ‖u • e + (-u⁻¹) • y‖ ^ 2) ≤ s * (4 * δ) := by
      rw [h6]
      refine mul_le_mul_of_nonneg_left ?_ hs
      nlinarith
    have k2 : s * ‖y‖ ^ 2 ≤ s * δ := mul_le_mul_of_nonneg_left (hy2.trans hy4) hs
    have k3 : 2 * u * u⁻¹ * b e y = 2 * b e y := by rw [mul_assoc 2, huu, mul_one]
    have k4 : 2 * u * -u⁻¹ * b e y = -(2 * b e y) := by
      rw [mul_neg, mul_assoc 2, huu, mul_one, neg_mul]
    rw [h2, k3] at h4
    rw [h3, k4, neg_sq] at h5
    rw [abs_le] at h4 h5 hyq heq ⊢
    norm_num at h1
    constructor <;> linarith [h4.1, h4.2, h5.1, h5.2, hyq.1, hyq.2, heq.1, heq.2]
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- A quartic form on `ℝ^m` with `F ≤ a` on a net of mesh `δ ≤ 1/20` in the unit ball and the
convexity inequality has `F(x) ≤ (1 + 8δ)a|x|⁴`. -/
private theorem dirStage_quart {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (N : Finset (EuclideanSpace ℝ (Fin m)))
    (hN : ∀ x : EuclideanSpace ℝ (Fin m), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ)
    (F : EuclideanSpace ℝ (Fin m) → ℝ) (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hom : ∀ (t : ℝ) x, F (t • x) = t ^ 4 * F x)
    (hadd : ∀ x y, F (x + y) ≤ (1 + δ) ^ 3 * F x + (1 + 1 / δ) ^ 3 * F y)
    (a : ℝ) (ha : 0 ≤ a) (h : ∀ e ∈ N, F e ≤ a) (x : EuclideanSpace ℝ (Fin m)) :
    F x ≤ (1 + 8 * δ) * a * ‖x‖ ^ 4 := by
  have hd2 : δ ^ 2 ≤ δ / 20 := by nlinarith
  have hd3 : δ ^ 3 ≤ δ / 400 := by nlinarith
  have hcub : (1 + δ) ^ 3 ≤ 1 + 3.2 * δ := by nlinarith
  have hθ : δ * (1 + δ) ^ 3 ≤ 1.16 * δ := by nlinarith
  have hth : δ * (1 + δ) ^ 3 < 1 := by linarith
  refine (le_abs_self _).trans ((dirStage_sup F hF 4 (by norm_num) hom
    ((1 + δ) ^ 3 * a) (δ * (1 + δ) ^ 3) hth (fun s hs hsF x hx => ?_) x).trans ?_)
  · obtain ⟨e, heN, he⟩ := hN x hx
    have h1 := hadd e (x - e)
    rw [add_sub_cancel] at h1
    have h2 := (le_abs_self _).trans (hsF (x - e))
    have h3 := mul_le_mul_of_nonneg_left (h e heN) (show 0 ≤ (1 + δ) ^ 3 by positivity)
    have hy4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) he 4) hs
    have h5 := mul_le_mul_of_nonneg_left (h2.trans hy4) (show 0 ≤ (1 + 1 / δ) ^ 3 by positivity)
    have h6 : (1 + 1 / δ) ^ 3 * (s * δ ^ 4) = δ * (1 + δ) ^ 3 * s := by
      field_simp
      ring
    rw [abs_of_nonneg (hF0 x)]
    linarith
  · refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [div_le_iff₀ (by linarith)]
    have h1 : (1 + δ) ^ 3 ≤ (1 + 8 * δ) * (1 - δ * (1 + δ) ^ 3) := by
      have h2 := mul_le_mul_of_nonneg_left (sub_le_sub_left hθ 1) (show 0 ≤ 1 + 8 * δ by positivity)
      nlinarith
    calc (1 + δ) ^ 3 * a ≤ (1 + 8 * δ) * (1 - δ * (1 + δ) ^ 3) * a :=
          mul_le_mul_of_nonneg_right h1 ha
      _ = _ := by ring

/-- `F ≥ 0`. -/
private theorem dirStage_Fq_nonneg {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) (u : Site l → ℂ) :
    0 ≤ Fq d u :=
  Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hd a)

/-- The bilinear form of `‖Mv‖²` on real inputs: `A_{su + tw}` is a quadratic polynomial. -/
private theorem dirStage_Rq_comb (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (s t : ℝ)
    (u w : Fin kk → ℝ) :
    Rq d (colVec S (s • u + t • w)) = s ^ 2 * Rq d (colVec S u) + 2 * s * t *
      (∑ a, (star (((Rmat d * d.G) *ᵥ colVec S u) a) * ((Rmat d * d.G) *ᵥ colVec S w) a).re) +
      t ^ 2 * Rq d (colVec S w) := by
  have e : colVec S (s • u + t • w) = (s : ℂ) • colVec S u + (t : ℂ) • colVec S w := by
    funext x
    simp only [colVec, mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  unfold Rq l2sq
  rw [e, mulVec_add, mulVec_smul, mulVec_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.sq_norm, Complex.normSq_apply,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- `F_{tv} = t⁴F_v`. -/
private theorem dirStage_Fq_smul (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) (t : ℝ)
    (u : Fin kk → ℝ) : Fq d (colVec S (t • u)) = t ^ 4 * Fq d (colVec S u) := by
  have e : colVec S (t • u) = (t : ℂ) • colVec S u := by
    funext x
    simp [colVec, mulVec_smul]
  unfold Fq fourthC
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [e, mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, show |t| ^ 4 = t ^ 4 from Even.pow_abs ⟨2, rfl⟩ t, mul_div_assoc]

/-- `F_{u + w} ≤ (1 + δ)³F_u + (1 + 1/δ)³F_w` for nonnegative masses. -/
private theorem dirStage_Fq_add {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a)
    (S : Matrix (Site l) (Fin kk) ℝ) {δ : ℝ} (hδ : 0 < δ) (u w : Fin kk → ℝ) :
    Fq d (colVec S (u + w)) ≤
      (1 + δ) ^ 3 * Fq d (colVec S u) + (1 + 1 / δ) ^ 3 * Fq d (colVec S w) := by
  have e : colVec S (u + w) = colVec S u + colVec S w := by
    funext x
    simp [colVec, mulVec_add]
  unfold Fq fourthC
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [e, mulVec_add, Pi.add_apply, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (hd a)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 4).trans
    (dirStage_four (norm_nonneg _) (norm_nonneg _) hδ)

/-- `A_v` and `F_v` are continuous in `v`. -/
private theorem dirStage_cont (d : RespData l) (S : Matrix (Site l) (Fin kk) ℝ) :
    Continuous (fun u : Fin kk → ℝ => Rq d (colVec S u)) ∧
      Continuous fun u : Fin kk → ℝ => Fq d (colVec S u) := by
  have h1 : Continuous fun u : Fin kk → ℝ => colVec S u :=
    continuous_pi fun a => Complex.continuous_ofReal.comp
      ((continuous_apply a).comp (Continuous.matrix_mulVec continuous_const continuous_id))
  have h2 : ∀ a, Continuous fun u : Fin kk → ℝ => ((Rmat d * d.G) *ᵥ colVec S u) a := fun a =>
    (continuous_apply a).comp (Continuous.matrix_mulVec continuous_const h1)
  exact ⟨continuous_finsetSum _ fun a _ => (h2 a).norm.pow 2,
    continuous_finsetSum _ fun a _ => ((h2 a).norm.pow 4).div_const _⟩

/-- From the net to the sphere, (20.4) [eq:L5]: bounds of `A_v` and `F_v` on a net of the unit
ball give both lines of the test for every `v`. -/
private theorem dirStage_sphere {d : RespData l} (hd : ∀ a, 0 ≤ d.mass a) {q : Src l kk}
    (hP : IsOrthProj q.2) (hq : q.1 * q.2 = q.1) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 20)
    (N : Finset (EuclideanSpace ℝ (Fin kk))) (hN1 : ∀ y ∈ N, ‖y‖ ≤ 1)
    (hN : ∀ x : EuclideanSpace ℝ (Fin kk), ‖x‖ ≤ 1 → ∃ y ∈ N, ‖x - y‖ ≤ δ) {a f : ℝ}
    (ha : 0 ≤ a) (hf : 0 ≤ f) (hf1 : 8 * δ * f ≤ 1)
    (hA : ∀ y ∈ N, |Rq d (colVec q.1 y) - ∑ j, (q.2 *ᵥ y) j ^ 2| ≤ a)
    (hF : ∀ y ∈ N, Fq d (colVec q.1 y) ≤ f) :
    (∀ v : Fin kk → ℝ, |Rq d (colVec q.1 v) - ∑ j, (q.2 *ᵥ v) j ^ 2| ≤
      1.5 * a * ∑ j, (q.2 *ᵥ v) j ^ 2) ∧ DirFourth d (f + 1) q := by
  have hSP : ∀ v : Fin kk → ℝ, colVec q.1 (q.2 *ᵥ v) = colVec q.1 v := fun v => by
    funext x
    simp only [colVec, mulVec_mulVec, hq]
  have hPP : ∀ v : Fin kk → ℝ, q.2 *ᵥ (q.2 *ᵥ v) = q.2 *ᵥ v := fun v => by
    rw [mulVec_mulVec, hP.2]
  have hnorm : ∀ v : Fin kk → ℝ, ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin kk))‖ ^ 2 =
      ∑ j, v j ^ 2 := fun v => by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun j _ => by rw [Real.norm_eq_abs, sq_abs]
  have hof : Continuous fun x : EuclideanSpace ℝ (Fin kk) => (x : Fin kk → ℝ) :=
    PiLp.continuous_ofLp 2 _
  obtain ⟨hcR, hcF⟩ := dirStage_cont d q.1
  constructor
  · have h := dirStage_quad hδ hδ1 N hN1 hN
      (fun x => Rq d (colVec q.1 x) - ∑ j, (q.2 *ᵥ x) j ^ 2)
      (fun u w => (∑ a, (star (((Rmat d * d.G) *ᵥ colVec q.1 u) a) *
        ((Rmat d * d.G) *ᵥ colVec q.1 w) a).re) - ∑ j, (q.2 *ᵥ u) j * (q.2 *ᵥ w) j)
      ((hcR.comp hof).sub (continuous_finsetSum _ fun j _ => (((continuous_apply j).comp
        (Continuous.matrix_mulVec continuous_const continuous_id)).comp hof).pow 2))
      (fun s t x y => by
        have h1 := dirStage_Rq_comb d q.1 s t x y
        have h2 : ∑ j, (q.2 *ᵥ (s • (x : Fin kk → ℝ) + t • (y : Fin kk → ℝ))) j ^ 2 =
            (s ^ 2 * ∑ j, (q.2 *ᵥ x) j ^ 2) + (2 * s * t * ∑ j, (q.2 *ᵥ x) j * (q.2 *ᵥ y) j) +
              t ^ 2 * ∑ j, (q.2 *ᵥ y) j ^ 2 := by
          rw [mulVec_add, mulVec_smul, mulVec_smul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
            ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        change Rq d (colVec q.1 (s • (x : Fin kk → ℝ) + t • (y : Fin kk → ℝ))) -
          ∑ j, (q.2 *ᵥ (s • (x : Fin kk → ℝ) + t • (y : Fin kk → ℝ))) j ^ 2 = _
        rw [h1, h2]
        ring) a ha hA
    intro v
    have h1 := h (WithLp.toLp 2 (q.2 *ᵥ v))
    rw [hnorm] at h1
    simpa only [hSP, hPP] using h1
  · have h := dirStage_quart hδ hδ1 N hN (fun x => Fq d (colVec q.1 x)) (hcF.comp hof)
      (fun x => dirStage_Fq_nonneg hd _) (fun t x => dirStage_Fq_smul d q.1 t x)
      (fun x y => dirStage_Fq_add hd q.1 hδ x y) f hf hF
    intro v
    have h1 := h (WithLp.toLp 2 (q.2 *ᵥ v))
    rw [show ∀ r : ℝ, r ^ 4 = (r ^ 2) ^ 2 from fun r => by ring, hnorm] at h1
    simp only [hSP] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    linarith

end Net

/-! ### The failure of one net -/

/-- A constant times the logarithm is eventually below every positive power. -/
private theorem dirStage_log_le (c a : ℝ) (ha : 0 < a) :
    ∀ᶠ u : ℝ in atTop, c * Real.log u ≤ u ^ a := by
  have h := (isLittleO_log_rpow_atTop ha).bound (show 0 < (|c| + 1)⁻¹ by positivity)
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with u hu hu1
  have hu0 : 0 < u := by linarith
  have hl : 0 ≤ Real.log u := Real.log_nonneg hu1.le
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), inv_mul_eq_div,
    le_div_iff₀ (by positivity)] at hu
  have h1 : c * Real.log u ≤ |c| * Real.log u := mul_le_mul_of_nonneg_right (le_abs_self c) hl
  nlinarith

/-- The failure of the bounds of one net in (20.4) [eq:L5]: the entropy `(120B)^k` of the net,
`B = 𝔟^α`, is below half of the exponent `1/(2B²S)` of the martingale bounds, `S ≤ L₁YB²/u`, so the
sum is at most `exp(−(u/Y)𝔟^{−4α}/(4L₁))`. -/
theorem dirStage_fail (L₁ C₀ Ab : ℝ) (hL₁ : 1 ≤ L₁) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab) :
    ∃ u₀ : ℝ, ∀ u 𝔟 Y S : ℝ, u₀ ≤ u → 0 < 𝔟 → 𝔟 ≤ 2 * u → u ≤ 𝔟 ^ Ab → 0 < Y →
      Y ≤ C₀ * (2 + Real.log u) → 0 < S →
      S ≤ L₁ * Y * (𝔟 ^ alExp) ^ 2 / u → ∀ kk : ℕ, 1 ≤ kk →
      (kk : ℝ) ≤ u * 𝔟 ^ (-(9e-6 : ℝ)) →
      4 * (120 * 𝔟 ^ alExp) ^ kk * Real.exp (-(1 / 𝔟 ^ alExp) ^ 2 / (2 * S)) ≤
        Real.exp (-(1 / (4 * L₁) * (u / Y) * 𝔟 ^ (-(4 * alExp)))) := by
  have hα : 0 < alExp := by norm_num [alExp]
  have hAb0 : 0 < Ab := by linarith
  have ha : 0 < alExp / Ab * ((4 : ℕ) : ℝ) := by positivity
  obtain ⟨u₀, hu₀⟩ := Filter.eventually_atTop.1
    (((dirStage_log_le (2880 * L₁ * C₀) _ ha).and
      (dirStage_log_le (72 * L₁ * C₀) (3 / 4) (by norm_num))).and
      (eventually_ge_atTop (Real.exp 1)))
  refine ⟨u₀, fun u 𝔟 Y S hu h𝔟 h𝔟2 hub hY hYC hS hSle kk hkk hkk' => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hu₀ u hu
  have hu2 : 2 ≤ u := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 h3
  have h𝔟1 : 1 ≤ 𝔟 := by
    by_contra h
    have := Real.rpow_lt_one h𝔟.le (not_le.1 h) hAb0
    linarith
  obtain ⟨B, hB⟩ : ∃ B, B = 𝔟 ^ alExp := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos h𝔟 _
  rw [← hB] at hSle ⊢
  have hB4 : 𝔟 ^ (-(4 * alExp)) = 1 / B ^ 4 := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, one_div, ← Real.rpow_neg h𝔟.le]
    congr 1
    push_cast
    ring
  have hB9 : 𝔟 ^ (-(9e-6 : ℝ)) = 1 / B ^ 9 := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, one_div, ← Real.rpow_neg h𝔟.le]
    congr 1
    norm_num [alExp]
  have hBlow : u ^ (alExp / Ab) ≤ B := by
    rw [hB]
    calc u ^ (alExp / Ab) ≤ (𝔟 ^ Ab) ^ (alExp / Ab) :=
          Real.rpow_le_rpow hu0.le hub (by positivity)
      _ = 𝔟 ^ alExp := by
          rw [← Real.rpow_mul h𝔟.le]
          congr 1
          field_simp
  have hB4low : u ^ (alExp / Ab * ((4 : ℕ) : ℝ)) ≤ B ^ 4 := by
    rw [Real.rpow_mul hu0.le, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) hBlow 4
  have hBup : B ^ 4 ≤ u ^ (1 / 4 : ℝ) := by
    have h1 : B ≤ u ^ (2 * alExp) := by
      rw [hB]
      calc 𝔟 ^ alExp ≤ (2 * u) ^ alExp := Real.rpow_le_rpow h𝔟.le h𝔟2 hα.le
        _ ≤ (u ^ 2) ^ alExp := Real.rpow_le_rpow (by positivity) (by nlinarith) hα.le
        _ = u ^ (2 * alExp) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
            norm_num
    calc B ^ 4 ≤ (u ^ (2 * alExp)) ^ 4 := pow_le_pow_left₀ hB0.le h1 4
      _ = u ^ (2 * alExp * ((4 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]
      _ ≤ u ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [alExp])
  have hY3 : Y ≤ 3 * C₀ * Real.log u :=
    calc Y ≤ C₀ * (2 + Real.log u) := hYC
      _ ≤ C₀ * (3 * Real.log u) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ = 3 * C₀ * Real.log u := by ring
  have hI : 960 * L₁ * Y ≤ B ^ 4 :=
    calc 960 * L₁ * Y ≤ 960 * L₁ * (3 * C₀ * Real.log u) :=
          mul_le_mul_of_nonneg_left hY3 (by positivity)
      _ = 2880 * L₁ * C₀ * Real.log u := by ring
      _ ≤ u ^ (alExp / Ab * ((4 : ℕ) : ℝ)) := h1
      _ ≤ B ^ 4 := hB4low
  have hII : 24 * L₁ * (Y * B ^ 4) ≤ u := by
    have h5 : u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) = u := by
      rw [← Real.rpow_add hu0]
      norm_num
    calc 24 * L₁ * (Y * B ^ 4) ≤ (72 * L₁ * C₀ * Real.log u) * B ^ 4 := by
          have h6 := mul_le_mul_of_nonneg_left hY3 (show 0 ≤ 24 * L₁ by positivity)
          have h7 := mul_le_mul_of_nonneg_right h6 (pow_nonneg hB0.le 4)
          nlinarith
      _ ≤ u ^ (3 / 4 : ℝ) * u ^ (1 / 4 : ℝ) :=
          mul_le_mul h2 hBup (by positivity) (Real.rpow_nonneg hu0.le _)
      _ = u := h5
  obtain ⟨T, hT⟩ : ∃ T, T = u / (Y * B ^ 4) := ⟨_, rfl⟩
  have hT1 : 24 * L₁ ≤ T := by
    rw [hT, le_div_iff₀ (by positivity)]
    exact hII
  have e1 : T / (2 * L₁) ≤ (1 / B) ^ 2 / (2 * S) := by
    have h2S : 2 * S ≤ 2 * (L₁ * Y * B ^ 2 / u) := by linarith
    calc T / (2 * L₁) = (1 / B) ^ 2 / (2 * (L₁ * Y * B ^ 2 / u)) := by
          rw [hT]
          field_simp
      _ ≤ (1 / B) ^ 2 / (2 * S) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h2S
  have e2 : (4 : ℝ) ≤ Real.exp (T / (8 * L₁)) := by
    have h : 3 ≤ T / (8 * L₁) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith [Real.add_one_le_exp (T / (8 * L₁))]
  have k1 : (kk : ℝ) * B ^ 9 ≤ u := by
    rw [hB9] at hkk'
    have h := mul_le_mul_of_nonneg_right hkk' (pow_nonneg hB0.le 9)
    have h' : u * (1 / B ^ 9) * B ^ 9 = u := by field_simp
    linarith
  have e3 : (120 * B) ^ kk ≤ Real.exp (T / (8 * L₁)) := by
    have h1 : 120 * B ≤ Real.exp (120 * B) := by linarith [Real.add_one_le_exp (120 * B)]
    have h2 : (kk : ℝ) * (120 * B) ≤ T / (8 * L₁) := by
      rw [hT, div_div, le_div_iff₀ (by positivity)]
      calc (kk : ℝ) * (120 * B) * (Y * B ^ 4 * (8 * L₁)) = (kk * B ^ 5) * (960 * L₁ * Y) := by
            ring
        _ ≤ (kk * B ^ 5) * B ^ 4 := mul_le_mul_of_nonneg_left hI (by positivity)
        _ = kk * B ^ 9 := by ring
        _ ≤ u := k1
    calc (120 * B) ^ kk ≤ Real.exp (120 * B) ^ kk := pow_le_pow_left₀ (by positivity) h1 kk
      _ = Real.exp (kk * (120 * B)) := by rw [← Real.exp_natCast_mul]
      _ ≤ Real.exp (T / (8 * L₁)) := Real.exp_le_exp.2 h2
  have e4 : 4 * (120 * B) ^ kk ≤ Real.exp (T / (4 * L₁)) :=
    calc 4 * (120 * B) ^ kk ≤ Real.exp (T / (8 * L₁)) * Real.exp (T / (8 * L₁)) :=
          mul_le_mul e2 e3 (by positivity) (Real.exp_pos _).le
      _ = Real.exp (T / (4 * L₁)) := by
          rw [← Real.exp_add]
          congr 1
          field_simp
          ring
  rw [hB4]
  have e5 : 1 / (4 * L₁) * (u / Y) * (1 / B ^ 4) = T / (4 * L₁) := by
    rw [hT]
    field_simp
  rw [e5]
  calc 4 * (120 * B) ^ kk * Real.exp (-(1 / B) ^ 2 / (2 * S))
      ≤ Real.exp (T / (4 * L₁)) * Real.exp (-(T / (2 * L₁))) :=
        mul_le_mul e4 (Real.exp_le_exp.2 (by rw [neg_div]; exact neg_le_neg e1))
          (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-(T / (4 * L₁))) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

/-! ### Freezing one draw -/

section Put

variable {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type}

/-- The draw of the frozen history. -/
private theorem dirStage_put_draw (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) (ω : GridSpace ι n Ωs)
    (w : ι → ℝ) : drawAt (stageEst_put s₀ κ ω w) κ = w := by
  simp [drawAt, stageEst_put, hκ]

/-- Freezing twice. -/
private theorem dirStage_put_put (s₀ : ∀ k, Ωs k) (κ : ℕ) (ω : GridSpace ι n Ωs) (w w' : ι → ℝ) :
    stageEst_put s₀ κ (stageEst_put s₀ κ ω w) w' = stageEst_put s₀ κ ω w' := by
  unfold stageEst_put
  refine Prod.ext (funext fun k => ?_) (Prod.ext (funext fun j => ?_) rfl)
  · by_cases h : (k : ℕ) ≤ κ <;> simp [h]
  · by_cases h : (j : ℕ) < κ
    · simp [h]
    · simp [h]

variable [∀ k, MeasurableSpace (Ωs k)]

/-- The frozen history is a measurable function of the history and the draw. -/
private theorem dirStage_put_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) :
    Measurable fun p : GridSpace ι n Ωs × (ι → ℝ) => stageEst_put s₀ κ p.1 p.2 := by
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_)
    (Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_const)
  · by_cases h : (k : ℕ) ≤ κ
    · simp only [h, ite_true]
      exact (measurable_pi_apply k).comp (measurable_fst.comp measurable_fst)
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : (j : ℕ) < κ
    · simp only [h, ite_true]
      exact (measurable_pi_apply j).comp
        (measurable_fst.comp (measurable_snd.comp measurable_fst))
    · by_cases h' : (j : ℕ) = κ
      · simp only [h', lt_irrefl, ite_false, ite_true]
        exact measurable_snd
      · simp only [h, ite_false, h']
        exact measurable_const

/-- For a fixed draw the frozen history is measurable for the past. -/
private theorem dirStage_put_past (s₀ : ∀ k, Ωs k) (κ : ℕ) (w : ι → ℝ) :
    Measurable[gridPast κ] fun ω : GridSpace ι n Ωs => stageEst_put s₀ κ ω w := by
  let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast κ
  refine Measurable.prodMk (Measurable.of_eval fun k => ?_)
    (Measurable.prodMk (Measurable.of_eval fun j => ?_) measurable_const)
  · by_cases h : (k : ℕ) ≤ κ
    · simp only [h, ite_true]
      exact Measurable.of_comap_le (le_sup_of_le_left (le_iSup₂_of_le k h le_rfl))
    · simp only [h, ite_false]
      exact measurable_const
  · by_cases h : (j : ℕ) < κ
    · simp only [h, ite_true]
      exact Measurable.of_comap_le (le_sup_of_le_right (le_iSup₂_of_le j h le_rfl))
    · by_cases h' : (j : ℕ) = κ
      · simp only [h', lt_irrefl, ite_false, ite_true]
        exact measurable_const
      · simp only [h, ite_false, h']
        exact measurable_const

/-- A function of the past does not see the frozen part. -/
private theorem dirStage_agree (s₀ : ∀ k, Ωs k) {κ : ℕ} {β : Type*} [MeasurableSpace β]
    [MeasurableSingletonClass β] {f : GridSpace ι n Ωs → β} (hf : Measurable[gridPast κ] f)
    (ω : GridSpace ι n Ωs) (w : ι → ℝ) : f (stageEst_put s₀ κ ω w) = f ω := by
  set h : Bool → GridSpace ι n Ωs := fun b => if b then stageEst_put s₀ κ ω w else ω with hh
  have key : @Measurable Bool _ ⊥ (gridPast κ) h := by
    rw [measurable_iff_comap_le]
    simp only [gridPast, MeasurableSpace.comap_sup, MeasurableSpace.comap_iSup,
      MeasurableSpace.comap_comp]
    refine sup_le (iSup₂_le fun k hk => ?_) (iSup₂_le fun j hj => ?_)
    · have e : (fun ω : GridSpace ι n Ωs => ω.1 k) ∘ h = fun _ => ω.1 k := by
        funext b
        cases b <;> simp [hh, stageEst_put, hk]
      rw [e, MeasurableSpace.comap_const]
    · have e : (fun ω : GridSpace ι n Ωs => ω.2.1 j) ∘ h = fun _ => ω.2.1 j := by
        funext b
        cases b <;> simp [hh, stageEst_put, hj]
      rw [e, MeasurableSpace.comap_const]
  have h2 : @Measurable Bool _ ⊥ _ (f ∘ h) := hf.comp key
  have h3 := h2 (measurableSet_singleton (f ω))
  rw [MeasurableSpace.measurableSet_bot_iff] at h3
  have h4 : false ∈ (f ∘ h) ⁻¹' {f ω} := by simp [hh]
  have h5 : true ∈ (f ∘ h) ⁻¹' {f ω} := by
    rcases h3 with h3 | h3
    · rw [h3] at h4
      exact absurd h4 (Set.notMem_empty _)
    · rw [h3]
      trivial
  simpa [hh] using h5

/-- The draws are measurable. -/
private theorem dirStage_draw_meas (κ : ℕ) :
    Measurable[gridPast (κ + 1)] fun ω : GridSpace ι n Ωs => drawAt ω κ := by
  by_cases h : κ < n
  · simp only [drawAt, h, dite_true]
    exact Measurable.of_comap_le (le_sup_of_le_right
      (le_iSup₂_of_le (⟨κ, h⟩ : Fin n) (Nat.lt_succ_self κ) le_rfl))
  · simp only [drawAt, h, dite_false]
    exact measurable_const

variable [Fintype ι]

private theorem dirStage_gauss_prob : IsProbabilityMeasure (stdGauss ι) := by
  unfold stdGauss; infer_instance

variable (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]

private theorem dirStage_grid_prob : IsProbabilityMeasure (gridMeasure (ι := ι) P) := by
  have := dirStage_gauss_prob (ι := ι)
  unfold gridMeasure
  infer_instance

/-- The conditional expectation of a function that does not read the seed after step `κ` is the
integral over the frozen draw. -/
private theorem dirStage_freeze (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) (hinv : ∀ ω, φ (stageEst_put s₀ κ ω (drawAt ω κ)) = φ ω)
    (hint : Integrable φ (gridMeasure P)) :
    (gridMeasure P)[φ | gridPast κ] =ᵐ[gridMeasure P]
      fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have h := grid_freeze (ι := ι) P ⟨κ, hκ⟩ (fun ω => stageEst_put s₀ κ ω 0)
    (dirStage_put_past s₀ κ 0) (fun ω w => φ (stageEst_put s₀ κ ω w))
    (hφ.comp (dirStage_put_meas s₀ κ)) (by
      simp only [dirStage_put_put, e, hinv]
      exact hint)
  simp only [dirStage_put_put, e, hinv] at h
  exact h

/-- The integral over the frozen draw is measurable for the past. -/
private theorem dirStage_freeze_meas (s₀ : ∀ k, Ωs k) (κ : ℕ) {φ : GridSpace ι n Ωs → ℝ}
    (hφ : Measurable φ) :
    Measurable[gridPast κ] fun ω => ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι := by
  have := dirStage_gauss_prob (ι := ι)
  have h1 : StronglyMeasurable fun ω : GridSpace ι n Ωs =>
      ∫ w, φ (stageEst_put s₀ κ ω w) ∂stdGauss ι :=
    ((hφ.comp (dirStage_put_meas s₀ κ)).stronglyMeasurable).integral_prod_right' (ν := stdGauss ι)
  have h2 := h1.measurable.comp (dirStage_put_past (ι := ι) s₀ κ 0)
  simp only [Function.comp_def, dirStage_put_put] at h2
  exact h2

omit [Fintype ι] in
/-- The box `|w y| ≤ x` of the draws is measurable. -/
private theorem dirStage_freezeSet_meas [Finite ι] (x : ℝ) :
    MeasurableSet (gaussFreezeSet (ι := ι) x) := by
  have e : gaussFreezeSet (ι := ι) x = ⋂ y, {w | |w y| ≤ x} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  exact MeasurableSet.iInter fun y => measurableSet_le (by fun_prop) measurable_const

/-- On a past event, the draw of step `κ` leaves a set with the factor `P(E)`. -/
private theorem dirStage_draw_tail {κ : ℕ} (hκ : κ < n) {T : Set (ι → ℝ)} (hT : MeasurableSet T)
    {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast κ] E) :
    (gridMeasure P).real (E ∩ {ω | drawAt ω κ ∈ T}) =
      (stdGauss ι).real T * (gridMeasure P).real E := by
  have := dirStage_gauss_prob (ι := ι)
  have := dirStage_grid_prob (ι := ι) P
  have e : ∀ ω : GridSpace ι n Ωs, ω.2.1 ⟨κ, hκ⟩ = drawAt ω κ := fun ω => by simp [drawAt, hκ]
  have hd : Measurable fun ω : GridSpace ι n Ωs => drawAt ω κ :=
    (dirStage_draw_meas κ).mono (gridPast_le _) le_rfl
  have hEm := gridPast_le κ _ hE
  have hint : Integrable (fun ω : GridSpace ι n Ωs => T.indicator (fun _ => (1 : ℝ)) (drawAt ω κ))
      (gridMeasure P) := (integrable_const (1 : ℝ)).indicator (hd hT)
  have h := grid_freeze (ι := ι) P ⟨κ, hκ⟩ (fun _ => ()) measurable_const
    (fun _ w => T.indicator (fun _ => (1 : ℝ)) w)
    ((measurable_const.indicator hT).comp measurable_snd) (by simpa only [e] using hint)
  simp only [e] at h
  have h1 := setIntegral_condExp (gridPast_le κ) hint hE
  rw [setIntegral_congr_ae hEm (h.mono fun ω hω _ => hω)] at h1
  have e1 : (fun ω : GridSpace ι n Ωs => T.indicator (fun _ => (1 : ℝ)) (drawAt ω κ)) =
      {ω | drawAt ω κ ∈ T}.indicator fun _ => (1 : ℝ) := rfl
  have hS : MeasurableSet {ω : GridSpace ι n Ωs | drawAt ω κ ∈ T} := hd hT
  rw [e1, setIntegral_indicator hS, setIntegral_const, setIntegral_const,
    integral_indicator hT, setIntegral_const] at h1
  simp only [smul_eq_mul, mul_one] at h1
  rw [← h1, mul_comm]

end Put

/-! ### Compensated sums under a past event -/

section Compensated

/-- `e^y ≤ 1 + y + (y²/2)(1 + |y|)` for `|y| ≤ 1`. -/
private theorem dirStage_exp {y : ℝ} (hy : |y| ≤ 1) :
    Real.exp y ≤ 1 + y + y ^ 2 / 2 * (1 + |y|) := by
  have h := (abs_le.1 (Real.exp_bound hy (n := 3) (by norm_num))).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  have h3 : |y| ^ 3 = y ^ 2 * |y| := by rw [pow_succ, sq_abs]
  rw [h3] at h
  have h4 : 0 ≤ y ^ 2 * |y| := by positivity
  norm_num at h
  linarith

variable {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- The conditional exponential moment of a bounded centred variable. -/
private theorem dirStage_mgf [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : AEStronglyMeasurable X μ) {b c : ℝ} (hc : 0 ≤ c) (hb : ∀ᵐ ω ∂μ, |X ω| ≤ b)
    (h0 : μ[X | m] =ᵐ[μ] 0) (h2 : μ[fun ω => X ω ^ 2 | m] ≤ᵐ[μ] fun _ => c) (t : ℝ)
    (ht : |t| * (2 * b) < 1) :
    Integrable (fun ω => Real.exp (t * X ω)) μ ∧
      μ[fun ω => Real.exp (t * X ω) | m] ≤ᵐ[μ]
        fun _ => Real.exp (t ^ 2 * c / (2 * (1 - 2 * |t| * b))) := by
  obtain ⟨u, hu⟩ : ∃ u, u = |t| * b := ⟨_, rfl⟩
  have hu1 : u < 1 / 2 := by rw [hu]; linarith
  have htX : ∀ᵐ ω ∂μ, |t * X ω| ≤ u := hb.mono fun ω h => by
    rw [abs_mul, hu]; exact mul_le_mul_of_nonneg_left h (abs_nonneg t)
  have hu0 : 0 ≤ u := by
    obtain ⟨ω, hω⟩ := htX.exists
    exact (abs_nonneg _).trans hω
  have hXi : Integrable X μ :=
    Integrable.of_bound hX b (hb.mono fun ω h => by rwa [Real.norm_eq_abs])
  have hX2 : Integrable (fun ω => X ω ^ 2) μ :=
    Integrable.of_bound (hX.pow 2) (b ^ 2) (hb.mono fun ω h => by
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2)
  have hei : Integrable (fun ω => Real.exp (t * X ω)) μ :=
    Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable (hX.const_mul t))
      (Real.exp u) (htX.mono fun ω h => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.2 (abs_le.1 h).2)
  refine ⟨hei, ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, k = t ^ 2 / 2 * (1 + u) := ⟨_, rfl⟩
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hdom : (fun ω => Real.exp (t * X ω)) ≤ᵐ[μ] fun ω => 1 + (t * X ω + k * X ω ^ 2) := by
    filter_upwards [htX] with ω h
    refine (dirStage_exp (h.trans (by linarith))).trans ?_
    have h1 : (t * X ω) ^ 2 / 2 * (1 + |t * X ω|) ≤ (t * X ω) ^ 2 / 2 * (1 + u) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (t * X ω) ^ 2 / 2 * (1 + u) = k * X ω ^ 2 := by rw [hk]; ring
    linarith
  have hsum : Integrable (fun ω => t * X ω + k * X ω ^ 2) μ :=
    (hXi.const_mul t).add (hX2.const_mul k)
  have hE : μ[fun ω => 1 + (t * X ω + k * X ω ^ 2) | m] =ᵐ[μ]
      fun ω => 1 + (t * μ[X | m] ω + k * μ[fun ω => X ω ^ 2 | m] ω) := by
    have e1 := condExp_add (integrable_const (1 : ℝ) (μ := μ)) hsum m
    have e2 := condExp_add (hXi.const_mul t) (hX2.const_mul k) m
    have e3 := condExp_smul (μ := μ) t X m
    have e4 := condExp_smul (μ := μ) k (fun ω => X ω ^ 2) m
    filter_upwards [e1, e2, e3, e4] with ω h1 h2 h3 h4
    change μ[(fun _ => (1 : ℝ)) + (fun ω => t * X ω + k * X ω ^ 2) | m] ω = _
    rw [h1, Pi.add_apply, condExp_const hm]
    congr 1
    change μ[(fun ω => t * X ω) + (fun ω => k * X ω ^ 2) | m] ω = _
    rw [h2, Pi.add_apply]
    congr 1
  filter_upwards [condExp_mono hei ((integrable_const (1 : ℝ)).add hsum) hdom, hE, h0, h2]
    with ω h1 h3 h4 h5
  refine h1.trans ?_
  change μ[fun ω => 1 + (t * X ω + k * X ω ^ 2) | m] ω ≤ _
  rw [h3, h4]
  have h6 : k * c ≤ t ^ 2 * c / (2 * (1 - 2 * |t| * b)) := by
    have hd : 0 < 2 * (1 - 2 * |t| * b) := by linarith
    rw [le_div_iff₀ hd, hk, show 2 * |t| * b = 2 * u by rw [hu]; ring]
    have h7 : (1 + u) * (1 - 2 * u) ≤ 1 := by nlinarith
    have h8 := mul_le_mul_of_nonneg_left h7 (mul_nonneg (sq_nonneg t) hc)
    linarith
  have h7 := mul_le_mul_of_nonneg_left h5 hk0
  have h8 := Real.add_one_le_exp (t ^ 2 * c / (2 * (1 - 2 * |t| * b)))
  simp only [Pi.zero_apply, mul_zero, zero_add]
  linarith

/-- Conditional expectations given a past are the same under the measure conditioned on an event
of that past. -/
private theorem dirStage_cond [IsProbabilityMeasure μ] (hm : m ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[m] E) (hE0 : μ E ≠ 0) {f : Ω → ℝ} (hf : Integrable f μ) :
    (ProbabilityTheory.cond μ E)[f | m] =ᵐ[ProbabilityTheory.cond μ E] μ[f | m] := by
  have := cond_isProbabilityMeasure hE0
  have hint : ∀ {g : Ω → ℝ}, Integrable g μ → Integrable g (ProbabilityTheory.cond μ E) :=
    fun hg => hg.restrict.smul_measure (ENNReal.inv_ne_top.2 hE0)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm (hint hf)
    (fun s _ _ => (hint integrable_condExp).integrableOn) (fun s hs _ => ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  unfold ProbabilityTheory.cond
  rw [Measure.restrict_smul, integral_smul_measure, integral_smul_measure,
    Measure.restrict_restrict (hm _ hs), setIntegral_condExp hm hf (hs.inter hE)]

/-- A maximal bound for a compensated sum of bounded increments, given an event of the past. -/
private theorem dirStage_freedman [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ)
    (ξ : ℕ → Ω → ℝ) (c : ℕ → ℝ) (B : ℝ) (K : ℕ) (hξ : ∀ j, Measurable[𝓕 (j + 1)] (ξ j))
    (hb : ∀ j ω, |ξ j ω| ≤ B) (hc : ∀ j, 0 ≤ c j)
    (hv : ∀ j, μ[fun ω => ξ j ω ^ 2 | 𝓕 j] ≤ᵐ[μ] fun _ => c j) (E : Set Ω)
    (hE : MeasurableSet[𝓕 0] E) (x : ℝ) (hx : 0 ≤ x) :
    μ (E ∩ {ω | ∃ j ≤ K, x ≤ |∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)|}) ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 /
        (2 * ((∑ j ∈ Finset.range K, c j) + 4 * B * x)))) * μ E := by
  by_cases hE0 : μ E = 0
  · rw [hE0, mul_zero]
    exact (measure_mono_null Set.inter_subset_left hE0).le
  have hP := cond_isProbabilityMeasure hE0
  obtain ⟨ν, hν⟩ : ∃ ν, ν = ProbabilityTheory.cond μ E := ⟨_, rfl⟩
  rw [← hν] at hP
  have hac : ν ≪ μ := hν ▸ cond_absolutelyContinuous
  obtain ⟨ω₀, -⟩ : (Set.univ : Set Ω).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have := measure_univ (μ := μ)
    rw [h, measure_empty] at this
    exact zero_ne_one this
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0 ω₀)
  have hξ0 : ∀ j, Measurable (ξ j) := fun j => (hξ j).mono (𝓕.le _) le_rfl
  have hξi : ∀ j, Integrable (ξ j) μ := fun j =>
    Integrable.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hξi2 : ∀ j, Integrable (fun ω => ξ j ω ^ 2) μ := fun j =>
    Integrable.of_bound ((hξ0 j).pow_const 2).aestronglyMeasurable (B ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb j ω) 2)
  have hD : ∀ j, ν[ξ j | 𝓕 j] =ᵐ[ν] μ[ξ j | 𝓕 j] := fun j => by
    rw [hν]; exact dirStage_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi j)
  have hS : ∀ j, ν[fun ω => ξ j ω ^ 2 | 𝓕 j] =ᵐ[ν] μ[fun ω => ξ j ω ^ 2 | 𝓕 j] := fun j => by
    rw [hν]; exact dirStage_cond (𝓕.le j) (𝓕.mono (Nat.zero_le j) _ hE) hE0 (hξi2 j)
  have hiν : ∀ j, Integrable (ξ j) ν := fun j =>
    Integrable.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hDb : ∀ j, ∀ᵐ ω ∂ν, |μ[ξ j | 𝓕 j] ω| ≤ B := fun j => by
    exact hac.ae_le (ae_bdd_abs_condExp_of_ae_bdd_abs (ae_of_all _ fun ω => hb j ω))
  have hmem : ∀ j, MemLp (ξ j) 2 ν := fun j =>
    MemLp.of_bound (hξ0 j).aestronglyMeasurable B
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hb j ω)
  have hstep : ∀ j, ∀ t : ℝ, |t| * (2 * (2 * B)) < 1 →
      Integrable (fun ω => Real.exp (t * (ξ j ω - μ[ξ j | 𝓕 j] ω))) ν ∧
      ν[fun ω => Real.exp (t * (ξ j ω - μ[ξ j | 𝓕 j] ω)) | 𝓕 j] ≤ᵐ[ν]
        fun _ => Real.exp (t ^ 2 * c j / (2 * (1 - 2 * |t| * (2 * B)))) := by
    intro j t ht
    have hDi : Integrable (μ[ξ j | 𝓕 j]) ν :=
      Integrable.of_bound ((stronglyMeasurable_condExp.mono (𝓕.le j)).aestronglyMeasurable) B
        ((hDb j).mono fun ω h => by rwa [Real.norm_eq_abs])
    refine dirStage_mgf (𝓕.le j) ((hiν j).sub hDi).aestronglyMeasurable (hc j) ?_ ?_ ?_ t ht
    · filter_upwards [hDb j] with ω h
      exact (abs_sub _ _).trans (by linarith [hb j ω])
    · have h1 := condExp_sub (hiν j) hDi (𝓕 j)
      have h2 : ν[μ[ξ j | 𝓕 j] | 𝓕 j] = μ[ξ j | 𝓕 j] :=
        condExp_of_stronglyMeasurable (𝓕.le j) stronglyMeasurable_condExp hDi
      filter_upwards [h1, hD j] with ω h3 h4
      change ν[ξ j - μ[ξ j | 𝓕 j] | 𝓕 j] ω = 0
      rw [h3, Pi.sub_apply, h2, h4, sub_self]
    · have h1 := condVar_ae_le_condExp_sq (𝓕.le j) (hmem j)
      have h2 : ν[fun ω => (ξ j ω - μ[ξ j | 𝓕 j] ω) ^ 2 | 𝓕 j] =ᵐ[ν] Var[ξ j; ν | 𝓕 j] :=
        condExp_congr_ae ((hD j).mono fun ω h => by
          change (ξ j ω - μ[ξ j | 𝓕 j] ω) ^ 2 = (ξ j ω - ν[ξ j | 𝓕 j] ω) ^ 2
          rw [h])
      filter_upwards [h1, h2, hS j, hac.ae_le (hv j)] with ω h3 h4 h5 h6
      exact h4.le.trans (h3.trans (h5.le.trans h6))
  have hF := freedman_maximal (P := ν) 𝓕
    (fun j ω => ∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)) c (2 * B) K
    (fun j => Finset.measurable_sum _ fun i hi =>
      ((hξ i).mono (𝓕.mono (Finset.mem_range.1 hi)) le_rfl).sub
        ((stronglyMeasurable_condExp.measurable).mono
          (𝓕.mono (Finset.mem_range.1 hi).le) le_rfl))
    (fun ω => by simp) (by positivity) hc
    (fun j _ t ht => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact (hstep j t ht).1)
    (fun j _ t ht => by
      simp only [Finset.sum_range_succ, add_sub_cancel_left]
      exact (hstep j t ht).2) x hx
  obtain ⟨Q, hQ⟩ : ∃ Q : Set Ω,
      Q = {ω | ∃ j ≤ K, x ≤ |∑ i ∈ Finset.range j, (ξ i ω - μ[ξ i | 𝓕 i] ω)|} := ⟨_, rfl⟩
  rw [← hQ] at hF ⊢
  have h1 : μ (E ∩ Q) = ν Q * μ E := by
    rw [hν, cond_mul_eq_inter ((𝓕.le 0) _ hE)]
  rw [h1]
  refine mul_le_mul_left ?_ _
  rw [← ofReal_measureReal (μ := ν)]
  refine ENNReal.ofReal_le_ofReal (hF.trans_eq ?_)
  congr 4
  ring

end Compensated

section Maximal

variable {ι : Type*} [Fintype ι] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The maximal bound of the compensated sums given an event of the past at the first node: the
two factors of (20.4) [eq:L5] for one direction. -/
private theorem dirStage_max (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (s₀ : ∀ k, Ωs k) {k₀ r : ℕ} (hn : k₀ + r ≤ n) (ψ : ℕ → GridSpace ι n Ωs → ℝ) (c : ℕ → ℝ)
    {B : ℝ} (hψ : ∀ i < r, Measurable[gridPast (k₀ + (i + 1))] (ψ i))
    (hinv : ∀ i < r, ∀ ω, ψ i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = ψ i ω)
    (hb : ∀ i < r, ∀ ω, |ψ i ω| ≤ B) (hB : 0 ≤ B) (hc : ∀ i, 0 ≤ c i)
    {E : Set (GridSpace ι n Ωs)} (hE : MeasurableSet[gridPast k₀] E) {x : ℝ} (hx : 0 ≤ x) :
    gridMeasure P (E ∩ {ω | ∃ i ≤ r, x ≤ |stageDir_M s₀ k₀ ψ c ω i|}) ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 /
        (2 * ((∑ i ∈ Finset.range r, c i) + 4 * B * x)))) * gridMeasure P E := by
  have hprob := dirStage_grid_prob (ι := ι) P
  have hgp := dirStage_gauss_prob (ι := ι)
  set μ := gridMeasure (ι := ι) P with hμ
  set ℱ : Filtration ℕ (inferInstance : MeasurableSpace (GridSpace ι n Ωs)) :=
    { seq := fun i => gridPast (k₀ + i)
      mono' := fun i j h => gridPast_mono (by omega)
      le' := fun i => gridPast_le _ } with hℱ
  set D : ℕ → Set (GridSpace ι n Ωs) := fun i =>
    {ω | ∫ w, ψ i (stageEst_put s₀ (k₀ + i) ω w) ^ 2 ∂stdGauss ι ≤ c i} with hD
  set m : ℕ → GridSpace ι n Ωs → ℝ := fun i ω =>
    ∫ w, ψ i (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι with hm
  set ξ : ℕ → GridSpace ι n Ωs → ℝ := fun i => if i < r then (D i).indicator (ψ i) else 0 with hξ
  have hψ0 : ∀ i < r, Measurable (ψ i) := fun i hi => (hψ i hi).mono (gridPast_le _) le_rfl
  have hDm : ∀ i < r, MeasurableSet[gridPast (k₀ + i)] (D i) := fun i hi => by
    have h1 := dirStage_freeze_meas s₀ (k₀ + i) ((hψ0 i hi).pow_const 2)
    let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + i)
    exact measurableSet_le h1 measurable_const
  have hDput : ∀ i ω w, stageEst_put s₀ (k₀ + i) ω w ∈ D i ↔ ω ∈ D i := fun i ω w => by
    simp only [hD, Set.mem_ofPred_eq, dirStage_put_put]
  have hξr : ∀ i < r, ξ i = (D i).indicator (ψ i) := fun i hi => by simp only [hξ, hi, ite_true]
  have hξn : ∀ i, ¬ i < r → ξ i = 0 := fun i hi => by simp only [hξ, hi, ite_false]
  have hξm : ∀ i, Measurable[ℱ (i + 1)] (ξ i) := fun i => by
    by_cases hi : i < r
    · rw [hξr i hi]
      exact Measurable.indicator (hψ i hi) (gridPast_mono (by omega) _ (hDm i hi))
    · rw [hξn i hi]
      exact measurable_const
  have hξb : ∀ i ω, |ξ i ω| ≤ B := fun i ω => by
    by_cases hi : i < r
    · rw [hξr i hi]
      by_cases h : ω ∈ D i
      · rw [Set.indicator_of_mem h]
        exact hb i hi ω
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact hB
    · rw [hξn i hi, Pi.zero_apply, abs_zero]
      exact hB
  have hξ0 : ∀ i, Measurable (ξ i) := fun i => (hξm i).mono (ℱ.le _) le_rfl
  have hξinv : ∀ i < r, ∀ ω, ξ i (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = ξ i ω := by
    intro i hi ω
    rw [hξr i hi]
    by_cases h : ω ∈ D i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hDput i ω _).2 h), hinv i hi]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hDput i ω _).1 h)]
  have hξp : ∀ i < r, ∀ ω w, ξ i (stageEst_put s₀ (k₀ + i) ω w) =
      (D i).indicator (fun _ => ψ i (stageEst_put s₀ (k₀ + i) ω w)) ω := by
    intro i hi ω w
    rw [hξr i hi]
    by_cases h : ω ∈ D i
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((hDput i ω _).2 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (mt (hDput i ω _).1 h)]
  have hE1 : ∀ i, μ[ξ i | ℱ i] =ᵐ[μ] fun ω => if i < r then (D i).indicator (m i) ω else 0 := by
    intro i
    by_cases hi : i < r
    · have h := dirStage_freeze P s₀ (show k₀ + i < n by omega) (hξ0 i) (hξinv i hi)
        (Integrable.of_bound (hξ0 i).aestronglyMeasurable B
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hξb i ω))
      refine h.trans (ae_of_all _ fun ω => ?_)
      simp only [hi, ite_true, hξp i hi]
      by_cases h : ω ∈ D i
      · simp only [Set.indicator_of_mem h, hm]
      · simp only [Set.indicator_of_notMem h, integral_zero]
    · simp only [hi, ite_false, hξn i hi]
      rw [condExp_zero]
      rfl
  have hE2 : ∀ i, μ[fun ω => ξ i ω ^ 2 | ℱ i] ≤ᵐ[μ] fun _ => c i := by
    intro i
    by_cases hi : i < r
    · have h := dirStage_freeze P s₀ (show k₀ + i < n by omega) ((hξ0 i).pow_const 2)
        (fun ω => by rw [hξinv i hi])
        (Integrable.of_bound ((hξ0 i).pow_const 2).aestronglyMeasurable (B ^ 2)
          (ae_of_all _ fun ω => by
            rw [Real.norm_eq_abs, abs_pow]
            exact pow_le_pow_left₀ (abs_nonneg _) (hξb i ω) 2))
      filter_upwards [h] with ω h1
      refine h1.trans_le ?_
      simp only [hξp i hi]
      by_cases h : ω ∈ D i
      · simp only [Set.indicator_of_mem h]
        exact h
      · simp only [Set.indicator_of_notMem h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, integral_zero]
        exact hc i
    · simp only [hξn i hi, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      rw [condExp_const (ℱ.le i)]
      exact ae_of_all _ fun _ => hc i
  refine le_trans (measure_mono_ae ?_)
    (dirStage_freedman (μ := μ) ℱ ξ c B r hξm hξb hc hE2 E hE x hx)
  filter_upwards [ae_all_iff.2 hE1] with ω hω h
  obtain ⟨h1, i, hi, h2⟩ := h
  refine ⟨h1, i, hi, h2.trans_eq ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun i' hi' => ?_
  have hi'' : i' < r := (Finset.mem_range.1 hi').trans_le hi
  rw [hω i', hξr i' hi'']
  simp only [hi'', ite_true]
  by_cases h : ω ∈ D i'
  · rw [Set.indicator_of_mem h (ψ i'), Set.indicator_of_mem h (m i')]
    exact Set.indicator_of_mem h (fun ω => ψ i' ω - m i' ω)
  · rw [Set.indicator_of_notMem h (ψ i'), Set.indicator_of_notMem h (m i'), sub_zero]
    exact Set.indicator_of_notMem h (fun ω => ψ i' ω - m i' ω)

end Maximal

section Increments

variable {ι : Type*} {n : ℕ} {Ωs : Fin (n + 1) → Type}

variable [∀ k, MeasurableSpace (Ωs k)] [Fintype ι]

/-- The cut-off increments of an adapted process: the maximal bound of the compensated sums, and
the increment of the process at a step whose draw is in the box, where the cut-off is inactive and
the second moment is at most `c`. -/
private theorem dirStage_proc (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (s₀ : ∀ k, Ωs k) {k₀ r : ℕ} (hn : k₀ + r ≤ n) {box : ℕ → Set (ι → ℝ)}
    (hbox : ∀ i, MeasurableSet (box i)) {b : ℝ} (hb : 0 ≤ b) (f : ℕ → GridSpace ι n Ωs → ℝ)
    (hf : ∀ i ≤ r, Measurable[gridPast (k₀ + i)] (f i))
    (hinv : ∀ i < r, ∀ ω, f (i + 1) (stageEst_put s₀ (k₀ + i) ω (drawAt ω (k₀ + i))) = f (i + 1) ω)
    (c : ℕ → ℝ) (hc : ∀ i, 0 ≤ c i) {x : ℝ} (hx : 0 ≤ x) :
    (∀ E : Set (GridSpace ι n Ωs), MeasurableSet[gridPast k₀] E →
      (gridMeasure P).real
          (E ∩ {ω | ∃ i ≤ r, x ≤ |stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω i|}) ≤
        2 * Real.exp (-x ^ 2 / (2 * ((∑ i ∈ Finset.range r, c i) + 4 * b * x))) *
          (gridMeasure P).real E) ∧
    ∀ ω, ∀ i < r, drawAt ω (k₀ + i) ∈ box i →
      (∀ w ∈ box i, |f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω| ≤ b) →
      ∫ w, (box i).indicator (fun w => (f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) ^ 2) w
        ∂stdGauss ι ≤ c i →
      f (i + 1) ω = f i ω + (stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω (i + 1) -
          stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω i) +
        ∫ w, (box i).indicator (fun w => f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) w
          ∂stdGauss ι := by
  have hprob := dirStage_grid_prob (ι := ι) P
  have hfp : ∀ i ≤ r, ∀ ω w, f i (stageEst_put s₀ (k₀ + i) ω w) = f i ω := fun i hi ω w =>
    dirStage_agree s₀ (hf i hi) ω w
  have hdp : ∀ i < r, ∀ (ω : GridSpace ι n Ωs) w,
      drawAt (stageEst_put s₀ (k₀ + i) ω w) (k₀ + i) = w := fun i hi ω w =>
    dirStage_put_draw s₀ (show k₀ + i < n by omega) ω w
  constructor
  · intro E hE
    have h := dirStage_max P s₀ hn (stageDir_inc k₀ box b f) c (B := b) (fun i hi => ?_)
      (fun i hi ω => ?_) (fun i hi ω => ?_) hb hc hE hx
    · have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (measure_ne_top _ _)) h
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at h1
    · have h1 := dirStage_draw_meas (ι := ι) (Ωs := Ωs) (k₀ + i)
      have h2 := hf (i + 1) hi
      have h3 := (hf i hi.le).mono (gridPast_mono (show k₀ + i ≤ k₀ + (i + 1) by omega)) le_rfl
      let _ : MeasurableSpace (GridSpace ι n Ωs) := gridPast (k₀ + (i + 1))
      exact Measurable.indicator (measurable_const.max (measurable_const.min (h2.sub h3)))
        (h1 (hbox i))
    · unfold stageDir_inc
      by_cases h : drawAt ω (k₀ + i) ∈ box i
      · rw [Set.indicator_of_mem (show ω ∈ {ω | drawAt ω (k₀ + i) ∈ box i} from h),
          Set.indicator_of_mem (show _ ∈ {ω | drawAt ω (k₀ + i) ∈ box i} by
            rw [Set.mem_ofPred_eq, hdp i hi]; exact h), hinv i hi, hfp i hi.le]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | drawAt ω (k₀ + i) ∈ box i} from h),
          Set.indicator_of_notMem (show _ ∉ {ω | drawAt ω (k₀ + i) ∈ box i} by
            rw [Set.mem_ofPred_eq, hdp i hi]; exact h)]
    · unfold stageDir_inc
      by_cases h : ω ∈ {ω | drawAt ω (k₀ + i) ∈ box i}
      · rw [Set.indicator_of_mem h, abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
      · rw [Set.indicator_of_notMem h, abs_zero]
        exact hb
  · intro ω i hi hd hbd hc2
    have hcut : ∀ y : ℝ, |y| ≤ b → max (-b) (min b y) = y := fun y hy => by
      rw [min_eq_right (abs_le.1 hy).2, max_eq_right (abs_le.1 hy).1]
    have hput : ∀ w, stageDir_inc k₀ box b f i (stageEst_put s₀ (k₀ + i) ω w) =
        (box i).indicator (fun w => f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) w := by
      intro w
      unfold stageDir_inc
      by_cases h : w ∈ box i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show _ ∈ {ω | drawAt ω (k₀ + i) ∈ box i}
          by rw [Set.mem_ofPred_eq, hdp i hi]; exact h), hfp i hi.le, hcut _ (hbd w h)]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
          (show _ ∉ {ω | drawAt ω (k₀ + i) ∈ box i} by rw [Set.mem_ofPred_eq, hdp i hi]; exact h)]
    have hself : stageDir_inc k₀ box b f i ω = f (i + 1) ω - f i ω := by
      unfold stageDir_inc
      have h := hbd _ hd
      rw [hinv i hi] at h
      rw [Set.indicator_of_mem (show ω ∈ {ω | drawAt ω (k₀ + i) ∈ box i} from hd), hcut _ h]
    have hsq : ∀ w, stageDir_inc k₀ box b f i (stageEst_put s₀ (k₀ + i) ω w) ^ 2 =
        (box i).indicator (fun w => (f (i + 1) (stageEst_put s₀ (k₀ + i) ω w) - f i ω) ^ 2) w := by
      intro w
      rw [hput]
      by_cases h : w ∈ box i
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, zero_pow two_ne_zero]
    have hM : stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω (i + 1) -
        stageDir_M s₀ k₀ (stageDir_inc k₀ box b f) c ω i = stageDir_inc k₀ box b f i ω -
          ∫ w, stageDir_inc k₀ box b f i (stageEst_put s₀ (k₀ + i) ω w) ∂stdGauss ι := by
      unfold stageDir_M
      rw [Finset.sum_range_succ, add_sub_cancel_left, Set.indicator_of_mem]
      rw [Set.mem_ofPred_eq]
      simpa only [hsq] using hc2
    rw [hM, hself]
    simp only [hput]
    ring

end Increments

/-! ### The tail of the box of the draws -/

section Tail

/-- The Gaussian mass outside the box `|w y| ≤ x` is at most `2 N e^{−x²/2}`, `N` the number of
coordinates. -/
private theorem dirStage_tail (ι : Type) [Fintype ι] {x : ℝ} (hx : 0 < x) :
    (stdGauss ι).real (gaussFreezeSet (ι := ι) x)ᶜ ≤
      Fintype.card ι * (2 * Real.exp (-x ^ 2 / 2)) := by
  have := dirStage_gauss_prob (ι := ι)
  have hsub : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
    refine ⟨fun t => ?_, fun t => ?_⟩
    · simpa using integrable_exp_mul_gaussianReal (μ := 0) (v := 1) t
    · rw [mgf_id_gaussianReal]
      simp
  have hexp : Real.exp (-x ^ 2 / (2 * ((1 : NNReal) : ℝ))) = Real.exp (-x ^ 2 / 2) := by
    norm_num
  have hone : ∀ y : ι, (stdGauss ι).real {w | x < |w y|} ≤ 2 * Real.exp (-x ^ 2 / 2) := by
    intro y
    have hmp : MeasurePreserving (fun w : ι → ℝ => w y) (stdGauss ι) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : ι => gaussianReal 0 1) y
    have hT : MeasurableSet {t : ℝ | x < |t|} := measurableSet_lt measurable_const (by fun_prop)
    have h1 : (stdGauss ι).real {w | x < |w y|} = (gaussianReal 0 1).real {t | x < |t|} :=
      hmp.measureReal_preimage hT.nullMeasurableSet
    have h2 : {t : ℝ | x < |t|} ⊆ {t | x ≤ id t} ∪ {t | x ≤ (-id : ℝ → ℝ) t} := by
      intro t ht
      rcases lt_abs.1 (show x < |t| from ht) with h | h
      · exact Or.inl h.le
      · exact Or.inr h.le
    rw [h1]
    refine (measureReal_mono h2).trans ((measureReal_union_le _ _).trans ?_)
    have h3 : (gaussianReal 0 1).real {t : ℝ | x ≤ id t} ≤ _ := hsub.measure_ge_le hx.le
    have h4 : (gaussianReal 0 1).real {t : ℝ | x ≤ (-id : ℝ → ℝ) t} ≤ _ :=
      hsub.neg.measure_ge_le hx.le
    exact (add_le_add (h3.trans hexp.le) (h4.trans hexp.le)).trans_eq (by ring)
  have e : (gaussFreezeSet (ι := ι) x)ᶜ = ⋃ y ∈ (Finset.univ : Finset ι), {w | x < |w y|} := by
    ext w
    simp [gaussFreezeSet]
  rw [e]
  refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun y _ => hone y).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- A step variance `v ≤ V^{−12}` leaves the box `|w y| ≤ v^{−1/12}` with mass at most
`K V e^{−V²/4} v`, `V` the number of sites. -/
private theorem dirStage_tail_step {V v : ℝ} (hV : 1 ≤ V) (hv : 0 < v)
    (hvV : v ≤ V ^ (-12 : ℝ)) :
    V * (2 * Real.exp (-(v ^ (-(1 / 12) : ℝ)) ^ 2 / 2)) ≤
      5898240 * (V * Real.exp (-(V ^ 2 / 4))) * v := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (v ^ (-(1 / 12) : ℝ)) ^ 2 := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht6 : t ^ 6 = v⁻¹ := by
    rw [ht, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num [Real.rpow_neg_one]
  have ht' : t = v ^ (-(1 / 6) : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
    norm_num
  have hV2 : V ^ 2 ≤ t := by
    have h := Real.rpow_le_rpow_of_nonpos hv hvV (show (-(1 / 6) : ℝ) ≤ 0 by norm_num)
    rw [← Real.rpow_mul (by linarith : (0 : ℝ) ≤ V)] at h
    rw [ht']
    convert h using 1
    norm_num
  have h1 := Real.pow_div_factorial_le_exp (t / 4) (by positivity) 6
  have e : (t / 4) ^ 6 / ((Nat.factorial 6 : ℕ) : ℝ) = v⁻¹ / 2949120 := by
    rw [div_pow, ht6]
    norm_num [Nat.factorial]
    ring
  rw [e] at h1
  have h3 : Real.exp (-(t / 4)) ≤ 2949120 * v := by
    rw [Real.exp_neg]
    calc (Real.exp (t / 4))⁻¹ ≤ (v⁻¹ / 2949120)⁻¹ := inv_anti₀ (by positivity) h1
      _ = 2949120 * v := by field_simp
  have h4 : Real.exp (-(t / 4)) ≤ Real.exp (-(V ^ 2 / 4)) :=
    Real.exp_le_exp.2 (by linarith)
  have hexpt : Real.exp (-t / 2) = Real.exp (-(t / 4)) * Real.exp (-(t / 4)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← ht, hexpt]
  have h5 : Real.exp (-(t / 4)) * Real.exp (-(t / 4)) ≤
      Real.exp (-(V ^ 2 / 4)) * (2949120 * v) :=
    mul_le_mul h4 h3 (Real.exp_pos _).le (Real.exp_pos _).le
  have h6 := mul_le_mul_of_nonneg_left h5 (show (0 : ℝ) ≤ 2 by norm_num)
  have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ V by linarith)
  exact h7.trans_eq (by ring)

end Tail


/-! ### The states of one stage -/

section State

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- The complex form of `U = RGS`: `UᴴU = Sᵀ(Im G)S`, from the Ward identity
`Gᴴ diag(βy) G = Im G`. -/
private theorem dirStage_gram {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) (S : Matrix (Site l) (Fin kk) ℝ) :
    (srcU d S)ᴴ * srcU d S = (srcGram d S).map Complex.ofReal := by
  have hS : (S.map Complex.ofReal)ᴴ = Sᵀ.map Complex.ofReal := by
    ext i j
    simp
  have hm : ∀ {a b c : Type} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ),
      (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal :=
    fun A B => Matrix.map_mul (f := Complex.ofRealHom)
  rw [srcGram, hm, hm, ← hW, ← hS, srcU, conjTranspose_mul, conjTranspose_mul,
    diagonal_conjTranspose]
  have e : diagonal (star fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) *
      diagonal (fun x => ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ)) =
      diagonal fun x => ((d.β * d.y x : ℝ) : ℂ) := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext x
    rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (hβ x)]
  rw [← e]
  simp only [Matrix.mul_assoc]

/-- The resolvent of a complex symmetric base is symmetric. -/
private theorem dirStage_G_symm {H0 : Matrix (Site l) (Site l) ℂ} (hH : H0ᵀ = H0) (E 𝔪 γ Y : ℝ)
    (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (baseData H0 E 𝔪 γ Y p ν).Gᵀ = (baseData H0 E 𝔪 γ Y p ν).G := by
  have hP : (fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν)ᵀ =
      fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν := by
    simp only [fieldPencil, respHam', transpose_sub, transpose_add, hH, diagonal_transpose,
      transpose_smul, transpose_one]
  simp only [baseData, transpose_smul, transpose_nonsing_inv, hP]

omit [NeZero l] in
/-- A real symmetric matrix is complex symmetric. -/
private theorem dirStage_realSym {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) :
    H0ᵀ = H0 := by
  ext a b
  have h := congrFun (congrFun hH.1 a) b
  rw [conjTranspose_apply] at h
  rw [transpose_apply, ← h, Complex.star_def, Complex.conj_eq_iff_im.2 (hH.2 b a)]

/-- The Ward identity at a positive root of (4.2) for a real symmetric base. -/
private theorem dirStage_ward {H0 : Matrix (Site l) (Site l) ℂ} (hH : RealSym H0) {E 𝔪 γ Y : ℝ}
    (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (hr : IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν) :
    let d := baseData H0 E 𝔪 γ Y p ν
    d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal := by
  intro d
  set β := remVar γ p.2
  set A := fieldPencil (respHam' H0 p.1) E β ν with hA
  have hAe : A = respHam' H0 p.1 - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x) := by
    ext i k
    simp only [hA, fieldPencil, Matrix.sub_apply, Matrix.smul_apply, diagonal_apply,
      Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hAG : (respHam' H0 p.1 - diagonal (fun x => (E : ℂ) + (β : ℂ) * ν x)) * A⁻¹ = 1 := by
    rw [← hAe]
    exact Matrix.mul_nonsing_inv A hr.1
  have hherm : (respHam' H0 p.1).IsHermitian :=
    hH.1.add (isHermitian_diagonal_of_self_adjoint _ (funext fun x => Complex.conj_ofReal (p.1 x)))
  have hw := Anderson2D.Ward.imaginaryPart_sub_diagonal hherm hAG
  have hdG : d.G = ((Y⁻¹ : ℝ) : ℂ) • A⁻¹ := rfl
  have hsymm : d.Gᵀ = d.G := dirStage_G_symm (dirStage_realSym hH) E 𝔪 γ Y p ν
  have hAsymm : ∀ a b, A⁻¹ b a = A⁻¹ a b := by
    intro a b
    have h := congrFun (congrFun hsymm a) b
    rw [transpose_apply, hdG, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul] at h
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (inv_pos.2 hY).ne') h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hd : (fun x => ((d.β * d.y x : ℝ) : ℂ)) =
      fun x => (Y : ℂ) * (((E : ℂ) + (β : ℂ) * ν x).im : ℂ) := by
    funext x
    have h1 : d.β = Y ^ 2 * β := rfl
    have h2 : d.y x = (ν x).im / Y := by
      change (ν x / (Y : ℂ)).im = _
      exact Complex.div_ofReal_im _ _
    have h3 : ((E : ℂ) + (β : ℂ) * ν x).im = β * (ν x).im := by
      simp [Complex.add_im, Complex.mul_im]
    rw [h1, h2, h3]
    push_cast
    field_simp
  have hdiag : diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) =
      (Y : ℂ) • diagonal (fun x => (((E : ℂ) + (β : ℂ) * ν x).im : ℂ)) := by
    rw [hd, ← diagonal_smul]
    rfl
  have hall : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      ((Y⁻¹ : ℝ) : ℂ) • star ((Y⁻¹ : ℝ) : ℂ) • (Y : ℂ) •
        (A⁻¹ᴴ * diagonal (fun x => (((E : ℂ) + (β : ℂ) * ν x).im : ℂ)) * A⁻¹) := by
    rw [hdiag, hdG, conjTranspose_smul]
    simp only [Matrix.smul_mul, Matrix.mul_smul]
    rw [smul_comm (star ((Y⁻¹ : ℝ) : ℂ)) (Y : ℂ)]
  rw [hall, ← hw, hdG]
  ext a b
  have him : (imaginaryPart A⁻¹ : Matrix (Site l) (Site l) ℂ) a b =
      ((A⁻¹ a b).im : ℂ) := by
    rw [imaginaryPart_apply_coe, star_eq_conjTranspose, Matrix.smul_apply, Matrix.smul_apply,
      Matrix.sub_apply, conjTranspose_apply, hAsymm a b, Complex.star_def, Complex.sub_conj,
      smul_eq_mul, Complex.real_smul]
    push_cast
    linear_combination -((A⁻¹ a b).im : ℂ) * Complex.I_mul_I
  simp only [Matrix.smul_apply, him, map_apply, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal, Complex.im_ofReal_mul]
  push_cast
  field_simp

/-- `F` and `ℋ` do not see the default root: a state with a positive root comes from a root. -/
private theorem dirStage_root_of {H0 : Matrix (Site l) (Site l) ℂ} {E 𝔪 γ Y : ℝ} (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} (h : SrcRoot (baseData H0 E 𝔪 γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, hy, hν, -, -⟩ := h
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set A := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hA
  have h1 : ∀ x, ν x = A⁻¹ x x := fun x => by
    have h2 := hν x
    simp only [baseData, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, ← hA] at h2
    rw [div_eq_inv_mul] at h2
    exact mul_left_cancel₀ (inv_ne_zero hYc) h2
  have h2 : ∀ x, 0 < (ν x).im := fun x => by
    have h3 : 0 < (ν x / (Y : ℂ)).im := hy x
    rw [Complex.div_ofReal_im] at h3
    exact (div_pos_iff_of_pos_right hY).1 h3
  refine ⟨?_, h1, h2⟩
  by_contra hdet
  have h3 : A⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit A hdet
  have h4 := h2 0
  rw [h1, h3] at h4
  simp at h4

/-- The step variance and the times of a step inside the grid. -/
private theorem dirStage_time {n : ℕ} (g : GridNodes n) (γ : ℝ) {κ : ℕ} (hκ : κ < n) :
    g.stepVarN γ κ = remVar γ (gridTime g κ) - remVar γ (gridTime g (κ + 1)) ∧
      gridTime g κ < gridTime g (κ + 1) := by
  have h1 : gridTime g κ = g.time (Fin.castSucc ⟨κ, hκ⟩) := by
    simp only [gridTime]
    congr 1
    ext
    simp
    omega
  have h2 : gridTime g (κ + 1) = g.time (Fin.succ ⟨κ, hκ⟩) := by
    simp only [gridTime]
    congr 1
    ext
    simp
    omega
  refine ⟨by rw [GridNodes.stepVarN, dite_eq_left hκ, GridNodes.stepVar, h1, h2], ?_⟩
  rw [h1, h2]
  exact g.strictMono Fin.castSucc_lt_succ

end State

section Process

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The base matrix of a stage is measurable for the past at its start. -/
private theorem dirStage_base_meas {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {k : ℕ → ℕ} (Y : ℝ) (j : ℕ) (hk : Monotone k)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) :
    Measurable[gridPast (k j)] fun ω => stageBaseE Y ℰ ω (j + 1) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  have he : ∀ j'' ∈ Finset.range (j + 1), Measurable (ℰ j'') := fun j'' hj'' =>
    (hm j'').mono (gridPast_mono (hk (by have := Finset.mem_range.1 hj''; omega))) le_rfl
  refine Measurable.of_eval_matrix _ fun x z => ?_
  simp only [stageBaseE, Matrix.add_apply, Matrix.smul_apply, map_apply, Matrix.sum_apply,
    smul_eq_mul]
  exact ((Complex.measurable_ofReal.comp (Finset.measurable_sum _ fun j'' hj'' =>
    (he j'' hj'').eval_matrix)).const_mul _).const_add _

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base matrix of a stage is real symmetric. -/
private theorem dirStage_base_sym {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    (Y : ℝ) (j : ℕ) (hs : ∀ j ω, (ℰ j ω).IsSymm) (ω : GridSpace (Site l) n Ωs) :
    RealSym (stageBaseE Y ℰ ω (j + 1)) := by
  have him : ∀ x z, (stageBaseE Y ℰ ω (j + 1) x z).im = 0 := fun x z => by
    simp [stageBaseE, hopping, apply_ite Complex.im]
  have hsum : (∑ j' ∈ Finset.range (j + 1), ℰ j' ω)ᵀ = ∑ j' ∈ Finset.range (j + 1), ℰ j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (hs j' ω).eq
  have hT : (stageBaseE Y ℰ ω (j + 1))ᵀ = stageBaseE Y ℰ ω (j + 1) := by
    simp only [stageBaseE, transpose_add, hopping_transpose_eq, transpose_smul, ← transpose_map,
      hsum]
  refine ⟨?_, him⟩
  ext x z
  rw [conjTranspose_apply, Complex.star_def, Complex.conj_eq_iff_im.2 (him z x)]
  exact congrFun (congrFun hT x) z

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The native diagonal after one step from the past. -/
private theorem dirStage_gridX_put (g : GridNodes n) (s₀ : ∀ k, Ωs k) {κ : ℕ} (hκ : κ < n)
    (γ : ℝ) (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    gridX g γ (κ + 1) (stageEst_put s₀ κ ω w) =
      gridX g γ κ ω + Real.sqrt (g.stepVarN γ κ) • w := by
  have h1 := gridX_succ_sub g γ κ hκ (stageEst_put s₀ κ ω w)
  have h2 : gridX g γ κ (stageEst_put s₀ κ ω w) = gridX g γ κ ω := by
    funext x
    unfold gridX
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · simp [stageEst_put, h]
    · rfl
  rw [h2, sub_eq_iff_eq_add'] at h1
  rw [h1]
  funext y
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dirStage_put_draw s₀ hκ]

section Run

variable (E u γ 𝔟 ρ : ℝ) (m : ℂ) (g : GridNodes n)
  (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (j : ℕ)

/-- The state `i` of a stage, up to the incoming state of the next join, is the state of the run
of the stage at the node `k_j + i`. -/
private theorem dirStage_edge_run (hk : StrictMono k) (ω : GridSpace (Site l) n Ωs) (i : ℕ)
    (hi : i ≤ k (j + 1) - k j) :
    edgeDs E u γ 𝔟 ρ m g ℰ k ω j i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) := by
  have h1 : k j ≤ k (j + 1) := (hk (Nat.lt_succ_self j)).le
  rw [edgeDs]
  split_ifs with h
  · rw [stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k hk ω j (k j + i) (Nat.le_add_right _ _)
      (by omega)]
  · have e : k j + i = k (j + 1) := by omega
    rw [e, stageRunDataE_eq_pre]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The run of a stage depends on the join nodes only up to its own join. -/
private theorem dirStage_run_nodes {k' : ℕ → ℕ} (hkk : ∀ j' ≤ j, k' j' = k j')
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageRunE E u γ 𝔟 ρ m g ℰ k' ω j i = stageRunE E u γ 𝔟 ρ m g ℰ k ω j i := by
  have hof : ∀ j' ≤ j, ∀ ν, stagePreOfE E u γ m g ℰ k' ω j' ν =
      stagePreOfE E u γ m g ℰ k ω j' ν := fun j' h ν => by
    simp only [stagePreOfE]
    rw [hkk j' h]
  have hpost : ∀ j' ≤ j, ∀ ν, stagePostE E u γ 𝔟 m g ℰ k' ω j' ν =
      stagePostE E u γ 𝔟 m g ℰ k ω j' ν := fun j' h ν => by
    unfold stagePostE
    rw [hof j' h ν]
  have hpre : ∀ j' ≤ j, stagePreRootE E u γ 𝔟 ρ m g ℰ k' ω j' =
      stagePreRootE E u γ 𝔟 ρ m g ℰ k ω j' := by
    intro j'
    induction j' with
    | zero =>
      intro h
      simp only [stagePreRootE]
      rw [hkk 0 h]
    | succ j' ih =>
      intro h
      have h' : j' ≤ j := by omega
      simp only [stagePreRootE]
      rw [hpost j' h', ih h', hkk j' h', hkk (j' + 1) h]
  simp only [stageRunE]
  rw [hpost j le_rfl, hpre j le_rfl, hkk j le_rfl]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The states of the run of a stage depend on the join nodes only up to its own join. -/
private theorem dirStage_run_data_nodes {k' : ℕ → ℕ} (hkk : ∀ j' ≤ j, k' j' = k j')
    (ω : GridSpace (Site l) n Ωs) (i : ℕ) :
    stageRunDataE E u γ 𝔟 ρ m g ℰ k' ω j i = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j i := by
  unfold stageRunDataE
  rw [dirStage_run_nodes E u γ 𝔟 ρ m g ℰ k j hkk ω i]

/-- The root and the fields `G`, `ν` of the state of a stage at a node are measurable for the past
at that node. -/
private theorem dirStage_meas (hk : StrictMono k) (hs : ∀ j ω, (ℰ j ω).IsSymm)
    (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j)) {i : ℕ} (hi : i ≤ k (j + 1) - k j) :
    Measurable[gridPast (k j + i)]
        (fun ω => (stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).isSome) ∧
      Measurable[gridPast (k j + i)]
        (fun ω => (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).G) ∧
      Measurable[gridPast (k j + i)]
        (fun ω => (stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).ν) := by
  obtain ⟨k', hk'def⟩ : ∃ k' : ℕ → ℕ, k' = fun j' => if j' ≤ j then k j' else k j' + 1 :=
    ⟨_, rfl⟩
  have hkk : ∀ j' ≤ j, k' j' = k j' := fun j' h => by simp only [hk'def, ite_eq_left h]
  have hge : ∀ j', k j' ≤ k' j' := fun j' => by
    simp only [hk'def]
    split_ifs <;> omega
  have hk' : StrictMono k' := fun a b hab => by
    have h := hk hab
    simp only [hk'def]
    split_ifs <;> omega
  have hnext : k' (j + 1) = k (j + 1) + 1 := by
    simp only [hk'def, ite_eq_right (Nat.not_succ_le_self j)]
  have hΦ : ∀ j' i', Measurable[gridPast (k' j')] fun ω : GridSpace (Site l) n Ωs =>
      (oneCell ℰ).Φ j' ω i' := fun j' _ =>
    (hm j').mono (gridPast_mono (hge j')) le_rfl
  have hV : ∀ j' i', Measurable[gridPast (k' j')] fun ω : GridSpace (Site l) n Ωs =>
      (oneCell ℰ).V j' ω i' := fun _ _ => measurable_const
  obtain ⟨h1, h2, h3⟩ := stageData_measurable E u γ 𝔟 ρ m g (oneCell ℰ) k' hk'.monotone hΦ hV
    (k j + i)
  have hE : stageCorrE (oneCell ℰ) = ℰ :=
    funext fun j => funext fun ω => stageCorrE_oneCell ℰ hs j ω
  have hl : k' j ≤ k j + i := by rw [hkk j le_rfl]; exact Nat.le_add_right _ _
  have hjk : k j < k (j + 1) := hk (Nat.lt_succ_self j)
  have hu : k j + i < k' (j + 1) := by rw [hnext]; omega
  have hdata : ∀ ω, stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) =
      stageData E u γ 𝔟 ρ m g (oneCell ℰ) k' ω (k j + i) := fun ω => by
    rw [← dirStage_run_data_nodes E u γ 𝔟 ρ m g ℰ k j hkk ω,
      stageRunDataE_eq_data E u γ 𝔟 ρ m g ℰ k' hk' ω j (k j + i) hl hu,
      stageDataE_oneCell E u γ 𝔟 ρ m g ℰ k' hs]
  have hrun : ∀ ω, stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) =
      stageRoot E u γ 𝔟 ρ m g (oneCell ℰ) k' ω (k j + i) := fun ω => by
    rw [← dirStage_run_nodes E u γ 𝔟 ρ m g ℰ k j hkk ω,
      stageRunE_eq_root E u γ 𝔟 ρ m g ℰ k' hk' ω j (k j + i) hl hu, stageRoot_eq_E, hE]
  refine ⟨?_, ?_, ?_⟩
  · simp only [hrun]
    exact h1
  · simp only [hdata]
    exact h2
  · simp only [hdata]
    exact h3

/-- The root at a node of a stage does not see the frozen draw. -/
private theorem dirStage_run_put (s₀ : ∀ k, Ωs k) (hk : StrictMono k)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j))
    (hY : m.im ≠ 0) {i : ℕ} (hi : i ≤ k (j + 1) - k j) (ω : GridSpace (Site l) n Ωs)
    (w : Site l → ℝ) :
    stageRunE E u γ 𝔟 ρ m g ℰ k (stageEst_put s₀ (k j + i) ω w) j (k j + i) =
      stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) := by
  obtain ⟨h1, -, h3⟩ := dirStage_meas E u γ 𝔟 ρ m g ℰ k j hk hs hm hi
  have e1 := dirStage_agree s₀ h1 ω w
  have e3 := dirStage_agree s₀ h3 ω w
  have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  have e4 : (stageRunE E u γ 𝔟 ρ m g ℰ k (stageEst_put s₀ (k j + i) ω w) j (k j + i)).getD 0 =
      (stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).getD 0 := by
    funext x
    have h := congrFun e3 x
    simp only [stageRunDataE, baseData] at h
    exact (div_left_inj₀ hYc).1 h
  revert e1 e4
  cases stageRunE E u γ 𝔟 ρ m g ℰ k (stageEst_put s₀ (k j + i) ω w) j (k j + i) <;>
    cases stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i) <;> simp

/-- The next state of a stage as a function of the past and the draw. -/
private theorem dirStage_st_put (s₀ : ∀ k, Ωs k) (hk : StrictMono k)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j))
    (hY : m.im ≠ 0) {i : ℕ} (hi : i < k (j + 1) - k j) (hn : k j + i < n)
    (ω : GridSpace (Site l) n Ωs) (w : Site l → ℝ) :
    stageRunDataE E u γ 𝔟 ρ m g ℰ k (stageEst_put s₀ (k j + i) ω w) j (k j + i + 1) =
      baseData (stageBaseE m.im ℰ ω (j + 1)) E u γ m.im
        (gridX g γ (k j + i) ω + Real.sqrt (g.stepVarN γ (k j + i)) • w,
          gridTime g (k j + i + 1))
        (((stageRunE E u γ 𝔟 ρ m g ℰ k ω j (k j + i)).bind
          (baseStep (stageBaseE m.im ℰ ω (j + 1)) E γ ρ
            (gridX g γ (k j + i) ω + Real.sqrt (g.stepVarN γ (k j + i)) • w,
              gridTime g (k j + i + 1)))).getD 0) := by
  have hB : stageBaseE m.im ℰ (stageEst_put s₀ (k j + i) ω w) (j + 1) =
      stageBaseE m.im ℰ ω (j + 1) :=
    dirStage_agree s₀ ((dirStage_base_meas m.im j hk.monotone hm).mono
      (gridPast_mono (by omega)) le_rfl) ω w
  have hR := dirStage_run_put E u γ 𝔟 ρ m g ℰ k j s₀ hk hs hm hY hi.le ω w
  have hX := dirStage_gridX_put g s₀ hn γ ω w
  unfold stageRunDataE
  rw [stageRunE_succ E u γ 𝔟 ρ m g ℰ k _ j (k j + i) (Nat.le_add_right _ _), hR, hB, hX]

/-- The state at a node depends on the draw of the step before it only. -/
private theorem dirStage_st_inv (s₀ : ∀ k, Ωs k) (hk : StrictMono k)
    (hs : ∀ j ω, (ℰ j ω).IsSymm) (hm : ∀ j, Measurable[gridPast (k j)] (ℰ j))
    (hY : m.im ≠ 0) {i : ℕ} (hi : i < k (j + 1) - k j) (hn : k j + i < n)
    (ω : GridSpace (Site l) n Ωs) :
    stageRunDataE E u γ 𝔟 ρ m g ℰ k (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) j
        (k j + i + 1) = stageRunDataE E u γ 𝔟 ρ m g ℰ k ω j (k j + i + 1) := by
  rw [dirStage_st_put E u γ 𝔟 ρ m g ℰ k j s₀ hk hs hm hY hi hn]
  have hX : gridX g γ (k j + i + 1) ω = gridX g γ (k j + i) ω +
      Real.sqrt (g.stepVarN γ (k j + i)) • drawAt ω (k j + i) := by
    funext y
    have h := congrFun (gridX_succ_sub g γ (k j + i) hn ω) y
    rw [Pi.sub_apply] at h
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← h]
    ring
  unfold stageRunDataE
  rw [stageRunE_succ E u γ 𝔟 ρ m g ℰ k ω j (k j + i) (Nat.le_add_right _ _), hX]

end Run

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- A run of positive imaginary parts is a run that exists. -/
private theorem dirStage_some {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {E 𝔪 γ Y : ℝ} {p : (Site l → ℝ) × ℝ} {o : Option (Site l → ℂ)}
    (hy : ∀ x, 0 < (baseData H0 E 𝔪 γ Y p (o.getD 0)).y x) : o.isSome = true := by
  cases o with
  | some _ => simp
  | none =>
    have := hy 0
    simp [baseData, RespData.y] at this

end Process


/-! ### The forms `A_v` and `F_v`, and the scalar bounds -/

section Forms

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-- `A_v = vᵀSᵀ(Im G)Sv` at a state with the Ward identity. -/
private theorem dirStage_Rq_gram {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) (S : Matrix (Site l) (Fin kk) ℝ)
    (v : Fin kk → ℝ) : Rq d (colVec S v) = v ⬝ᵥ (srcGram d S *ᵥ v) := by
  have hS : colVec S v = S.map Complex.ofReal *ᵥ fun j => (v j : ℂ) := by
    funext x
    simp [colVec, mulVec, dotProduct]
  have h := dirStage_gram hβ hW S
  have h1 : star (srcU d S *ᵥ fun j => (v j : ℂ)) ⬝ᵥ (srcU d S *ᵥ fun j => (v j : ℂ)) =
      ((v ⬝ᵥ (srcGram d S *ᵥ v) : ℝ) : ℂ) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h]
    simp only [dotProduct, mulVec, Pi.star_apply, map_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [← h1, hS, Rq, mulVec_mulVec]
  simp only [l2sq, dotProduct, Pi.star_apply, Complex.ofReal_sum, Complex.ofReal_pow]
  exact Finset.sum_congr rfl fun a _ => (Complex.conj_mul' _).symm

/-- For a source with Gram `P` one has `A_v = |Pv|²`. -/
private theorem dirStage_start {d : RespData l} (hβ : ∀ x, 0 ≤ d.β * d.y x)
    (hW : d.Gᴴ * diagonal (fun x => ((d.β * d.y x : ℝ) : ℂ)) * d.G =
      (d.G.map Complex.im).map Complex.ofReal) {q : Src l kk} (hP : IsOrthProj q.2)
    (hq : srcGram d q.1 = q.2) (v : Fin kk → ℝ) :
    Rq d (colVec q.1 v) = ∑ j, (q.2 *ᵥ v) j ^ 2 := by
  have h2 : (q.2 *ᵥ v) ⬝ᵥ (q.2 *ᵥ v) = v ⬝ᵥ (q.2 *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
  rw [dirStage_Rq_gram hβ hW, hq, ← h2]
  simp only [dotProduct, sq]

omit [NeZero l] in
/-- `|Pv| ≤ |v|`. -/
private theorem dirStage_contract {P : Matrix (Fin kk) (Fin kk) ℝ} (hP : IsOrthProj P)
    (v : Fin kk → ℝ) : ∑ j, (P *ᵥ v) j ^ 2 ≤ ∑ j, v j ^ 2 := by
  have h1 : ∑ j, (P *ᵥ v) j ^ 2 = v ⬝ᵥ (P *ᵥ v) := by
    have h : (P *ᵥ v) ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ v) := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hP.1.eq, mulVec_mulVec, hP.2, dotProduct_comm]
    simpa only [dotProduct, sq] using h
  have h2 : 0 ≤ ∑ j, (v j - (P *ᵥ v) j) ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have h3 : ∑ j, (v j - (P *ᵥ v) j) ^ 2 =
      (∑ j, v j ^ 2) - 2 * (v ⬝ᵥ (P *ᵥ v)) + ∑ j, (P *ᵥ v) j ^ 2 := by
    rw [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  linarith

/-- `A_v` and `F_v` are measurable in the state and the source. -/
private theorem dirStage_form_meas {Ω : Type*} [MeasurableSpace Ω] {D : Ω → RespData l}
    {S : Ω → Matrix (Site l) (Fin kk) ℝ} {β m : ℝ} (hβ : ∀ ω, (D ω).β = β) (hm : ∀ ω, (D ω).m = m)
    (hG : Measurable fun ω => (D ω).G) (hν : Measurable fun ω => (D ω).ν) (hS : Measurable S)
    (v : Fin kk → ℝ) : (Measurable fun ω => Rq (D ω) (colVec (S ω) v)) ∧
      Measurable fun ω => Fq (D ω) (colVec (S ω) v) := by
  have hg : ∀ x z, Measurable fun ω => (D ω).G x z := fun x z => hG.eval_matrix
  have hs : ∀ x z, Measurable fun ω => S ω x z := fun x z => hS.eval_matrix
  have hy : ∀ x, Measurable fun ω => (D ω).y x := fun x =>
    Complex.measurable_im.comp ((measurable_pi_apply x).comp hν)
  have hU : ∀ x, Measurable fun ω => ‖((Rmat (D ω) * (D ω).G) *ᵥ colVec (S ω) v) x‖ := fun x => by
    have e : ∀ ω, ((Rmat (D ω) * (D ω).G) *ᵥ colVec (S ω) v) x =
        ((Real.sqrt (β * (D ω).y x) : ℝ) : ℂ) *
          ∑ z, (D ω).G x z * ((∑ j, S ω z j * v j : ℝ) : ℂ) := fun ω => by
      rw [← mulVec_mulVec, Rmat, mulVec_diagonal, hβ]
      rfl
    simp only [e]
    exact ((Complex.measurable_ofReal.comp (((hy x).const_mul β).sqrt)).mul
      (Finset.measurable_sum _ fun z _ => (hg x z).mul (Complex.measurable_ofReal.comp
        (Finset.measurable_sum _ fun j _ => (hs z j).mul_const _)))).norm
  constructor
  · exact Finset.measurable_sum _ fun x _ => (hU x).pow_const 2
  · refine Finset.measurable_sum _ fun x _ => ((hU x).pow_const 4).div ?_
    simp only [RespData.mass, RespData.h, hβ, hm]
    exact ((hy x).pow_const 2).const_mul _

end Forms

section Scalar

/-- The drift of `F_v` before contact, by Young's inequality, with a constant fixed before the
contact level. -/
private theorem dirStage_young {C κ A F R : ℝ} (hA : A ≤ 3 / 2) (hF : 0 ≤ F) (hC : 0 ≤ C)
    (hκ : κ ≤ 1 / 16)
    (h : R ≤ -F + C * Real.sqrt F * A + κ * F ^ (3 / 4 : ℝ) * Real.sqrt A) :
    R ≤ -(F / 2) + (9 / 4 * C ^ 2 + 1) := by
  have h1 : C * Real.sqrt F * A ≤ F / 4 + 9 / 4 * C ^ 2 := by
    have h2 : C * Real.sqrt F * A ≤ C * Real.sqrt F * (3 / 2) :=
      mul_le_mul_of_nonneg_left hA (mul_nonneg hC (Real.sqrt_nonneg _))
    nlinarith [sq_nonneg (Real.sqrt F / 2 - 3 / 2 * C), Real.sq_sqrt hF]
  have h3 : F ^ (3 / 4 : ℝ) ≤ F + 1 := by
    rcases le_total F 1 with h | h
    · exact (Real.rpow_le_one hF h (by norm_num)).trans (by linarith)
    · have := Real.rpow_le_rpow_of_exponent_le h (show (3 / 4 : ℝ) ≤ 1 by norm_num)
      rw [Real.rpow_one] at this
      linarith
  have h4 : Real.sqrt A ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h5 : κ * F ^ (3 / 4 : ℝ) * Real.sqrt A ≤ 1 / 16 * (F + 1) * 2 := by
    have := Real.rpow_nonneg hF (3 / 4)
    gcongr
  linarith

/-- The size of the scale: `𝔟^α` beats `K` times four powers of the logarithm, and `𝔟^{16α} ≤ 𝔪`. -/
private theorem dirStage_size (K : ℝ) {Ab : ℝ} (hAb : 1 ≤ Ab) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    Real.exp 1 ≤ 𝔪 ∧ ∀ 𝔟 : ℝ, 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
      K * Real.log 𝔪 ^ 4 ≤ 𝔟 ^ alExp ∧ (𝔟 ^ alExp) ^ 16 ≤ 𝔪 := by
  have hAb0 : 0 < Ab := by linarith
  have hα : 0 < alExp := by norm_num [alExp]
  have ha : 0 < alExp / Ab := by positivity
  have h1 := (isLittleO_log_rpow_rpow_atTop 4 ha).bound (show 0 < (|K| + 1)⁻¹ by positivity)
  obtain ⟨m₀, h⟩ := Filter.eventually_atTop.1 (h1.and (Filter.eventually_ge_atTop (Real.exp 1)))
  refine ⟨m₀, fun 𝔪 h𝔪 => ?_⟩
  obtain ⟨h2, h3⟩ := h 𝔪 h𝔪
  have h𝔪2 : 2 ≤ 𝔪 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hm0 : 0 < 𝔪 := by linarith
  have hL0 : 0 < Real.log 𝔪 := Real.log_pos (by linarith)
  refine ⟨h3, fun 𝔟 h𝔟 h𝔟1 h𝔟2 => ⟨?_, ?_⟩⟩
  · have hp : 0 < 𝔪 ^ (alExp / Ab) := Real.rpow_pos_of_pos hm0 _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg hp.le,
      inv_mul_eq_div, le_div_iff₀ (by positivity), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h2
    have h4 : 𝔪 ^ (alExp / Ab) ≤ 𝔟 ^ alExp := by
      calc 𝔪 ^ (alExp / Ab) ≤ (𝔟 ^ Ab) ^ (alExp / Ab) := Real.rpow_le_rpow hm0.le h𝔟2 ha.le
        _ = 𝔟 ^ alExp := by
            rw [← Real.rpow_mul h𝔟.le]
            congr 1
            field_simp
    refine le_trans ?_ h4
    have h5 : 0 ≤ Real.log 𝔪 ^ 4 := by positivity
    nlinarith [le_abs_self K]
  · rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
    calc 𝔟 ^ (alExp * ((16 : ℕ) : ℝ)) ≤ (𝔪 ^ 2) ^ (alExp * ((16 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow h𝔟.le (by nlinarith) (by norm_num [alExp])
      _ = 𝔪 ^ (2 * (alExp * ((16 : ℕ) : ℝ))) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm0.le]
          norm_num
      _ ≤ 𝔪 ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [alExp])
      _ = 𝔪 := Real.rpow_one _

/-- The constants of a stage: with `Λ⁴` times the sum of all constants below `B = 𝔟^α`, the drift
of `A_v` is below `B^{−1}`, and the volume `V` dominates. -/
private theorem dirStage_consts {C CY L₀ C₂ K u B Y V M κ₀ : ℝ} (hC : 1 ≤ C) (hCY : 1 ≤ CY)
    (hL₀ : 1 ≤ L₀) (hC₂ : 0 ≤ C₂) (hK : 120 + (4 * C₂ + 10) + 5 * L₀ + C * CY ≤ K)
    (hu1 : 1 ≤ u) (hΛ : 1 ≤ Real.log u) (hKB : K * Real.log u ^ 4 ≤ B) (hB16 : B ^ 16 ≤ u)
    (hY0 : 0 < Y) (hY' : Y ≤ CY * Real.log u) (hV64 : u ^ 64 ≤ V) (hM : M = u / Y)
    (hκ₀ : κ₀ = C * Real.log u ^ 2 / Real.sqrt M) :
    (120 ≤ B ∧ 4 * C₂ + 10 ≤ B) ∧ B ≤ V ∧ u ≤ V ∧ 0 ≤ κ₀ ∧ κ₀ ≤ 1 / 16 ∧
      2 * L₀ * (3 / 2 * κ₀ + 1 / V) ≤ 1 / B := by
  have hC0 : 0 < C := by linarith
  have hu0 : 0 < u := by linarith
  have hCCY : 0 < C * CY := by positivity
  have hΛ4 : 1 ≤ Real.log u ^ 4 := one_le_pow₀ hΛ
  have hΛ14 : Real.log u ≤ Real.log u ^ 4 := le_self_pow₀ hΛ (by norm_num)
  have hKs : ∀ a, 0 ≤ a → a ≤ K → a * Real.log u ^ 4 ≤ B ∧ a * Real.log u ≤ B ∧ a ≤ B :=
    fun a ha haK => by
      have h1 : a * Real.log u ^ 4 ≤ B :=
        (mul_le_mul_of_nonneg_right haK (by positivity)).trans hKB
      exact ⟨h1, (mul_le_mul_of_nonneg_left hΛ14 ha).trans h1,
        (le_mul_of_one_le_right ha hΛ4).trans h1⟩
  have hK2 := (hKs 120 (by norm_num) (by linarith)).2.2
  have hK3 := (hKs (4 * C₂ + 10) (by linarith) (by linarith)).2.2
  have hK5 := (hKs (5 * L₀) (by linarith) (by linarith)).2.2
  have hK6 := (hKs (C * CY) hCCY.le (by linarith)).1
  have hB1 : 1 ≤ B := by linarith
  have hB0 : 0 < B := by linarith
  have huV : u ≤ V := (le_self_pow₀ hu1 (by norm_num)).trans hV64
  have hBi : ∀ i : ℕ, i ≤ 16 → B ^ i ≤ u := fun i hi => (pow_le_pow_right₀ hB1 hi).trans hB16
  have hBu : B ≤ u := by simpa using hBi 1 (by norm_num)
  have hV0 : 0 < V := by linarith
  refine ⟨⟨hK2, hK3⟩, hBu.trans huV, huV, ?_⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  have hκ₀0 : 0 ≤ κ₀ := by rw [hκ₀]; positivity
  have hκ₀7 : κ₀ ≤ 1 / B ^ 7 := by
    have h1 : κ₀ ^ 2 ≤ (1 / B ^ 7) ^ 2 := by
      have e1 : κ₀ ^ 2 = C ^ 2 * Real.log u ^ 4 * (Y / u) := by
        rw [hκ₀, div_pow, Real.sq_sqrt hM0.le, hM]
        field_simp
      have h2 : C ^ 2 * Real.log u ^ 4 * Y ≤ B ^ 2 := by
        calc C ^ 2 * Real.log u ^ 4 * Y ≤ C ^ 2 * Real.log u ^ 4 * (CY * Real.log u) :=
              mul_le_mul_of_nonneg_left hY' (by positivity)
          _ ≤ C ^ 2 * Real.log u ^ 4 * (CY * CY * Real.log u ^ 4) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have h3 : CY ≤ CY * CY := le_mul_of_one_le_left (by linarith) hCY
              exact mul_le_mul h3 hΛ14 (by linarith) (by positivity)
          _ = (C * CY * Real.log u ^ 4) ^ 2 := by ring
          _ ≤ B ^ 2 := pow_le_pow_left₀ (by positivity) hK6 2
      rw [e1, ← mul_div_assoc, div_pow, one_pow, div_le_div_iff₀ hu0 (by positivity), one_mul]
      calc C ^ 2 * Real.log u ^ 4 * Y * (B ^ 7) ^ 2 ≤ B ^ 2 * (B ^ 7) ^ 2 :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = B ^ 16 := by ring
        _ ≤ u := hB16
    exact (pow_le_pow_iff_left₀ hκ₀0 (by positivity) two_ne_zero).1 h1
  have hB2 : 1 / B ^ 7 ≤ 1 / B ^ 2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hB1 (by norm_num))
  have hB17 : 1 / B ^ 7 ≤ 1 / B :=
    one_div_le_one_div_of_le hB0 (le_self_pow₀ hB1 (by norm_num))
  have hBle : 1 / B ≤ 1 / 120 := one_div_le_one_div_of_le (by norm_num) hK2
  have hVi : 1 / V ≤ 1 / B ^ 2 :=
    one_div_le_one_div_of_le (by positivity) ((hBi 2 (by norm_num)).trans huV)
  have hVi0 : 0 < 1 / V := by positivity
  refine ⟨hκ₀0, by linarith, ?_⟩
  have h1 : 3 / 2 * κ₀ + 1 / V ≤ 5 / 2 * (1 / B ^ 2) := by linarith
  calc 2 * L₀ * (3 / 2 * κ₀ + 1 / V) ≤ 2 * L₀ * (5 / 2 * (1 / B ^ 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 5 * L₀ * (1 / B ^ 2) := by ring
    _ ≤ B * (1 / B ^ 2) := mul_le_mul_of_nonneg_right hK5 (by positivity)
    _ = 1 / B := by field_simp

/-- Monotonicity of the bounds (20.3) [eq:L2] in the constant. -/
private theorem dirStage_end_mono {l : ℕ} [NeZero l] {d : RespData l} {Cst Cst' P u 𝔟 : ℝ}
    (h𝔟 : 0 < 𝔟) (h : Cst ≤ Cst') (hd : EdgeEndState d Cst P u 𝔟) :
    EdgeEndState d Cst' P u 𝔟 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hd
  have hc : ∀ z, 0 < d.mass z := fun z => mul_pos (div_pos h1.2.1 h1.1) (pow_pos (h1.2.2.1 z) 2)
  have hm : ∀ {C : Matrix (Site l) (Site l) ℂ} {a b : ℝ}, a ≤ b → MixLe d.mass C a →
      MixLe d.mass C b := fun hab hC x =>
    (hC x).trans (mul_le_mul_of_nonneg_right hab (passDiagBase_wNorm_nonneg _ _ hc _))
  exact ⟨h1, h2, h3, h4.trans h, hm h h5, h6, fun w hw x => (h7 w hw x).trans h,
    fun w hw => hm (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg h𝔟.le _)) (h8 w hw), h9, h10⟩

/-- The operator bound is monotone in its constant. -/
private theorem dirStage_opNorm_mono {l : ℕ} [NeZero l] {M : Matrix (Site l) (Site l) ℂ}
    {t t' : ℝ} (ht : 0 ≤ t) (h : t ≤ t') (hM : OpNormLe M t) : OpNormLe M t' := fun x =>
  (hM x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht h 2)
    (Finset.sum_nonneg fun a _ => by positivity))

/-- The bounds (20.3) [eq:L2] with the exponent `P` of the inverse of `C` give the bounds of a
state of the terminal interval at the larger moment `u^κ`, `P ≤ 62κ`, `1 ≤ κ`. -/
private theorem dirStage_endState {l : ℕ} [NeZero l] {d : RespData l} {Cst P u 𝔟 κ : ℝ}
    (hu : 1 ≤ u) (hκ : 1 ≤ κ) (hP : P ≤ 62 * κ) (h : EdgeEndState d Cst P u 𝔟) :
    EndState d Cst (u ^ κ) 𝔟 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hu0 : 0 < u := by linarith
  have hΛ : 0 ≤ Real.log u := Real.log_nonneg hu
  refine ⟨h1, h2, h3, h4, h5, ?_, h7, h8, h9, ?_⟩
  · refine dirStage_opNorm_mono (by positivity) ?_ h6
    rw [Real.log_rpow hu0]
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ κ ^ 2 by nlinarith)
      (sq_nonneg (Real.log u))
    rw [mul_pow]
    linarith
  · refine dirStage_opNorm_mono (Real.rpow_nonneg hu0.le _) ?_ h10
    rw [← Real.rpow_mul hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)

end Scalar


/-! ### One step of the stage -/

section Step

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type}

omit [NeZero l] in
/-- The mass parameter of every state of the run of a stage is `𝔪/Y`. -/
private theorem dirStage_run_m (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) [NeZero l] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) :
    (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).m = 𝔪 / m.im := by
  simp only [stageRunDataE, baseData]

omit [NeZero l] in
/-- The variance parameter of the state of the run of a stage at the node `i` is
`Y² γ e^{−s_i}`. -/
private theorem dirStage_run_beta (E 𝔪 γ 𝔟 ρ : ℝ) (m : ℂ) [NeZero l] (g : GridNodes n)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ)
    (ω : GridSpace (Site l) n Ωs) (j i : ℕ) :
    (stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω j i).β = m.im ^ 2 * remVar γ (gridTime g i) := by
  simp only [stageRunDataE, baseData]

end Step

/-- One grid step along a stage (§20.2 [sub:closure-4]): the means and second moments of the
increments of `A_v` and `F_v` over a step of the native clock from `s` to `s'`, at the variance
`γ`, for the state `Xf w` after the draw `w` cut at `v^{−1/12}`. -/
private theorem dirStage_moments (Cst P B₀ aρ : ℝ) (hC : 1 ≤ Cst) (hP : 0 < P) (hB₀ : 31 ≤ B₀)
    (haρ : 19 ≤ aρ) : ∃ Ag u₀ : ℝ, ∀ u γ 𝔟 : ℝ, u₀ ≤ u → 0 < γ → γ * u ≤ 1 → 0 < 𝔟 → 𝔟 ≤ 2 * u →
    ∀ (l : ℕ) [NeZero l], u ^ 63 ≤ γ * (l : ℝ) ^ 2 → (l : ℝ) ≤ u ^ (B₀ + 1) →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E Y : ℝ), RealSym H0 → |E| ≤ 4 → 1 / Cst ≤ Y →
    Y ≤ Cst * Real.log u → ∀ (Z : Site l → ℝ) (s s' : ℝ) (ν : Site l → ℂ), 0 ≤ s → s < s' →
    s' ≤ 60 * Real.log u → s' - s ≤ ((l : ℝ) ^ 2) ^ (-Ag) →
    IsPositiveRoot (respHam' H0 Z) E (remVar γ s) ν →
    ∀ v₀ : Site l → ℝ, ∑ x, v₀ x ^ 2 ≤ u → ∀ v ρ : ℝ, v = remVar γ s - remVar γ s' →
    ρ = ((l : ℝ) ^ 2) ^ (-aρ) → ∀ Xf : (Site l → ℝ) → RespData l,
    (∀ w, Xf w = baseData H0 E u γ Y (Z + Real.sqrt v • w, s')
      ((baseStep H0 E γ ρ (Z + Real.sqrt v • w, s') ν).getD 0)) →
    EdgeEndState (baseData H0 E u γ Y (Z, s) ν) Cst P u 𝔟 →
    (∀ w ∈ gaussFreezeSet (v ^ (-(1 / 12) : ℝ)),
      |Rq (Xf w) (realVec v₀) - Rq (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)| ≤
        ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
      |Fq (Xf w) (realVec v₀) - Fq (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)| ≤
        ((l : ℝ) ^ 2) ^ (-(1 : ℝ))) ∧
    |∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator (fun w =>
        Rq (Xf w) (realVec v₀) - Rq (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)) w
        ∂stdGauss (Site l) - (s' - s) * rateA (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)| ≤
      (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
    |∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator (fun w =>
        (Rq (Xf w) (realVec v₀) - Rq (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)) ^ 2) w
        ∂stdGauss (Site l) - (s' - s) * brA (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)| ≤
      (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
    |∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator (fun w =>
        Fq (Xf w) (realVec v₀) - Fq (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)) w
        ∂stdGauss (Site l) - (s' - s) * rateF (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)| ≤
      (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) ∧
    |∫ w, (gaussFreezeSet (v ^ (-(1 / 12) : ℝ))).indicator (fun w =>
        (Fq (Xf w) (realVec v₀) - Fq (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)) ^ 2) w
        ∂stdGauss (Site l) - (s' - s) * brF (baseData H0 E u γ Y (Z, s) ν) (realVec v₀)| ≤
      (s' - s) * ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) := by
  obtain ⟨Ag, u₀, h⟩ := dirStep_moments Cst P B₀ aρ hC hP hB₀ haρ
  refine ⟨Ag, u₀, ?_⟩
  intro u γ 𝔟 hu hγ hγu h𝔟 h𝔟u l _ hlu hl' H0 E Y hH hE hY1 hY2 Z s s' ν hs0 hss hs' hδ hroot v₀
    hv₀ v ρ hv hρ Xf hX hst
  subst hv hρ
  have hXf : Xf = fun w => baseData H0 E u γ Y
      (Z + Real.sqrt (remVar γ s - remVar γ s') • w, s')
      ((baseStep H0 E γ (((l : ℝ) ^ 2) ^ (-aρ))
        (Z + Real.sqrt (remVar γ s - remVar γ s') • w, s') ν).getD 0) := funext hX
  subst hXf
  obtain ⟨h1, h2, h3, h4, h5⟩ := h u γ 𝔟 hu hγ hγu h𝔟 h𝔟u l hlu hl' H0 E Y hH hE hY1 hY2 Z s s' ν
    hs0 hss hs' hδ hroot v₀ hv₀ hst
  exact ⟨fun w hw => ⟨(h1 w hw).2.1, (h1 w hw).2.2⟩, h2, h3, h4, h5⟩

set_option maxHeartbeats 800000 in
-- one declaration carries the constants, the frozen process and the two sums of the stage
/-- (20.4) [eq:L5] on one terminal stage for one source. -/
theorem edge_dir : EdgeDirStmt := by
  intro Cst hC
  obtain ⟨C, hC1, hrates⟩ := dir_rates Cst hC
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℝ, C₂ = 9 / 4 * C ^ 2 + 1 := ⟨_, rfl⟩
  have hC₂0 : 0 ≤ C₂ := by rw [hC₂]; positivity
  have hC0 : 0 < C := by linarith
  refine ⟨2 * C₂ + 6, by linarith, ?_⟩
  intro c₀ C₀ Ab B₀ aρ L₀ hc₀ hC₀ hAb hB₀ haρ hL₀
  -- the constants
  obtain ⟨κe, hκe⟩ : ∃ κe : ℝ, κe = max 1 ((2 * B₀ + 1) / 62) := ⟨_, rfl⟩
  have hκe1 : 1 ≤ κe := hκe ▸ le_max_left _ _
  have hκeP : 2 * B₀ + 1 ≤ 62 * κe := by
    have h : (2 * B₀ + 1) / 62 ≤ κe := hκe ▸ le_max_right _ _
    linarith [(div_le_iff₀ (by norm_num : (0 : ℝ) < 62)).1 h]
  obtain ⟨C', hC'⟩ : ∃ C' : ℝ, C' = C * κe ^ 2 := ⟨_, rfl⟩
  have hC'1 : 1 ≤ C' := by
    rw [hC']
    nlinarith
  obtain ⟨CY, hCY⟩ : ∃ CY : ℝ, CY = max 1 (3 * C₀) := ⟨_, rfl⟩
  have hCY1 : 1 ≤ CY := hCY ▸ le_max_left _ _
  have hCY3 : 3 * C₀ ≤ CY := hCY ▸ le_max_right _ _
  obtain ⟨Cst', hCst'⟩ : ∃ Cst' : ℝ, Cst' = max Cst (max (1 / c₀) (3 * C₀)) := ⟨_, rfl⟩
  have hCst1 : Cst ≤ Cst' := hCst' ▸ le_max_left _ _
  have hCst2 : 1 / c₀ ≤ Cst' := hCst' ▸ (le_max_left _ _).trans (le_max_right _ _)
  have hCst3 : 3 * C₀ ≤ Cst' := hCst' ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hCst'1 : 1 ≤ Cst' := hC.trans hCst1
  have hCst'0 : 0 < Cst' := by linarith
  obtain ⟨Ag₀, u₁, hmom⟩ := dirStage_moments Cst' (2 * B₀ + 1) B₀ aρ hCst'1 (by linarith) hB₀ haρ
  obtain ⟨L₁, hL₁⟩ : ∃ L₁ : ℝ, L₁ = 2 * L₀ * C + 2 * L₀ + 4 := ⟨_, rfl⟩
  have hL₁1 : 1 ≤ L₁ := by
    have : 0 ≤ L₀ * C := by positivity
    rw [hL₁]
    linarith
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 120 + (4 * C₂ + 10) + 5 * L₀ + C' * CY + 8 * L₁ * CY :=
    ⟨_, rfl⟩
  obtain ⟨u₂, hsize⟩ := dirStage_size K hAb
  obtain ⟨u₃, hfail⟩ := dirStage_fail L₁ C₀ Ab hL₁1 hC₀ hAb
  refine ⟨1 / (8 * L₁), max Ag₀ 12, max (max u₁ u₂) (max u₃ (max (1 / c₀) (32 * 5898240 * L₀))),
    by positivity, ?_⟩
  intro u γ 𝔟 hu l _ E m n Ωs _ P _ g N k hE4 hB hRoot hmesh hdiv κ cr hΦ hV kk j q f Hist hkk
    hkk' hj hq hf0 hf _hHist ρ r ds hH
  obtain ⟨hγ, hγu, h𝔟, h𝔟u, hub, -, hlu, hl', -⟩ := hB
  obtain ⟨hY, hY', -⟩ := hRoot
  obtain ⟨hk, hkN, -, hkT, hlen⟩ := hdiv
  have hu₁ : u₁ ≤ u := (le_max_left _ _).trans ((le_max_left _ _).trans hu)
  have hu₂ : u₂ ≤ u := (le_max_right _ _).trans ((le_max_left _ _).trans hu)
  have hu₃ : u₃ ≤ u := (le_max_left _ _).trans ((le_max_right _ _).trans hu)
  have hu₄ : 1 / c₀ ≤ u :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  have hu₅ : 32 * 5898240 * L₀ ≤ u :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hu))
  obtain ⟨hue, hsz⟩ := hsize u hu₂
  obtain ⟨hKB, hB16⟩ := hsz 𝔟 h𝔟 h𝔟u hub
  have hu1 : 1 ≤ u := (Real.one_le_exp zero_le_one).trans hue
  have hu0 : 0 < u := by linarith
  have hΛ : 1 ≤ Real.log u := (Real.le_log_iff_exp_le hu0).2 hue
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 𝔟 ^ alExp := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; exact Real.rpow_pos_of_pos h𝔟 _
  have hB4 : 𝔟 ^ (-(4 * alExp)) = 1 / B ^ 4 := by
    rw [hB, ← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le, one_div, ← Real.rpow_neg h𝔟.le]
    congr 1
    push_cast
    ring
  have hBx : 𝔟 ^ (-alExp) = 1 / B := by rw [hB, Real.rpow_neg h𝔟.le, one_div]
  rw [← hB] at hKB hB16 hf
  -- the volume
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have hV0' : 0 ≤ V := by rw [hVdef]; positivity
  have hV64 : u ^ 64 ≤ V := by
    have hlu' : u ^ 63 ≤ γ * V := by rw [hVdef]; exact hlu
    have h1 : γ * V ≤ V / u := by
      rw [le_div_iff₀ hu0, mul_right_comm]
      exact mul_le_of_le_one_left hV0' hγu
    have h2 := (le_div_iff₀ hu0).1 (hlu'.trans h1)
    rwa [← pow_succ] at h2
  have hY0 : 0 < m.im := lt_of_lt_of_le hc₀ hY
  have hV1 : 1 ≤ V := (one_le_pow₀ hu1).trans hV64
  have hV0 : 0 < V := by linarith
  have hl1 : 1 ≤ (l : ℝ) ^ 2 := by rw [← hVdef]; exact hV1
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = u / m.im := ⟨_, rfl⟩
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = C' * Real.log u ^ 2 / Real.sqrt M := ⟨_, rfl⟩
  have hYCY : m.im ≤ CY * Real.log u := by
    calc m.im ≤ C₀ * (2 + Real.log u) := hY'
      _ ≤ C₀ * (3 * Real.log u) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      _ = 3 * C₀ * Real.log u := by ring
      _ ≤ CY * Real.log u := mul_le_mul_of_nonneg_right hCY3 (by linarith)
  have hL₁0 : 0 < L₁ := by linarith
  have hCY0 : 0 < CY := by linarith
  have hCK : C' * CY ≥ 0 := by positivity
  have hKL : 8 * L₁ * CY ≤ K := by
    rw [hK]
    have : 0 ≤ L₀ := by linarith
    linarith
  obtain ⟨⟨hK2, hK3⟩, hBV, huV, hκ₀0, hκ₀7, hκ₁x⟩ := dirStage_consts hC'1 hCY1 hL₀ hC₂0
    (by rw [hK]; have : 0 ≤ 8 * L₁ * CY := by positivity
        linarith) hu1 hΛ hKB hB16 hY0 hYCY hV64 hM hκ₀
  have hB1 : 1 ≤ B := by linarith
  have hΛ14 : Real.log u ≤ Real.log u ^ 4 := le_self_pow₀ hΛ (by norm_num)
  have hYB : 8 * L₁ * m.im ≤ B := by
    calc 8 * L₁ * m.im ≤ 8 * L₁ * (CY * Real.log u) :=
          mul_le_mul_of_nonneg_left hYCY (by positivity)
      _ = (8 * L₁ * CY) * Real.log u := by ring
      _ ≤ K * Real.log u ^ 4 := mul_le_mul hKL hΛ14 (by linarith)
          ((by positivity : (0 : ℝ) ≤ 8 * L₁ * CY).trans hKL)
      _ ≤ B := hKB
  have hmeshA : g.mesh ≤ ((l : ℝ) ^ 2) ^ (-Ag₀) :=
    (show g.mesh ≤ ((l : ℝ) ^ 2) ^ (-max Ag₀ 12) from hmesh).trans
      (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_left _ _)))
  have hmesh12 : g.mesh ≤ V ^ (-12 : ℝ) := by
    rw [hVdef]
    exact (show g.mesh ≤ ((l : ℝ) ^ 2) ^ (-max Ag₀ 12) from hmesh).trans
      (Real.rpow_le_rpow_of_exponent_le hl1 (neg_le_neg (le_max_right _ _)))
  have hmesh3 : g.mesh ≤ 1 :=
    hmesh12.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by norm_num))
  -- the stage
  have hkj : k (j + 1) ≤ k N := hk.monotone hj
  have hkjn : k (j + 1) ≤ n := hkj.trans hkN
  have hkjj : k j < k (j + 1) := hk (Nat.lt_add_one j)
  have hkr : k j + r = k (j + 1) := by simp only [r]; omega
  have hrn : ∀ i < r, k j + i + 1 ≤ k (j + 1) := fun i hi => by simp only [r] at hi; omega
  have hprob := dirStage_grid_prob (ι := Site l) P
  let s₀ : ∀ k, Ωs k := fun k => (nonempty_of_isProbabilityMeasure (P k)).some
  have hsE : ∀ j ω, (stageCorrE' cr j ω).IsSymm := fun j ω => stageCorrE'_isSymm cr j ω
  have hmE : ∀ j, Measurable[gridPast (k j)] (stageCorrE' cr j) := fun j =>
    stageCorrE'_measurable k cr hΦ hV j
  let st : GridSpace (Site l) n Ωs → ℕ → RespData l := fun ω i =>
    stageRunDataE E u γ 𝔟 ρ m g (stageCorrE' cr) k ω j (k j + i)
  have hds : ∀ ω, ∀ i ≤ r, ds ω i = st ω i := fun ω i hi =>
    dirStage_edge_run E u γ 𝔟 ρ m g (stageCorrE' cr) k j hk ω i hi
  let δ : ℕ → ℝ := fun i => gridTime g (k j + i + 1) - gridTime g (k j + i)
  let t : ℕ → ℝ := fun i => gridTime g (k j + i) - gridTime g (k j)
  let box : ℕ → Set (Site l → ℝ) := fun i =>
    gaussFreezeSet (g.stepVarN γ (k j + i) ^ (-(1 / 12) : ℝ))
  have hbox : ∀ i, MeasurableSet (box i) := fun i => dirStage_freezeSet_meas _
  have hδ0 : ∀ i, 0 ≤ δ i := fun i => sub_nonneg.2 (bgm_time_mono g (by omega))
  have hδm : ∀ i, δ i ≤ g.mesh := fun i => bgm_step_le_mesh g _
  have hsum : ∑ i ∈ Finset.range r, δ i = t r := by
    have h := Finset.sum_range_sub (fun i => gridTime g (k j + i)) r
    simp only [Nat.add_zero] at h
    exact h
  have htr : t r ≤ 2 * L₀ := by
    have := (hlen j hj).2
    simp only [t, hkr]
    exact this
  have htm : ∀ i ≤ r, t i ≤ 2 * L₀ := fun i hi => le_trans
    (sub_le_sub_right (bgm_time_mono g (by omega)) _) htr
  -- the rates
  have hM0 : 0 < M := by rw [hM]; positivity
  have hstm : ∀ ω i, (st ω i).m = M := fun ω i => by
    simp only [st]
    rw [dirStage_run_m, hM]
  have hBle : 1 / B ≤ 1 / 120 := one_div_le_one_div_of_le (by norm_num) hK2
  have hVi0 : 0 < 1 / V := by positivity
  have hVi1 : 1 / V ≤ 1 := (div_le_one hV0).2 hV1
  obtain ⟨κ₁, hκ₁⟩ : ∃ κ₁ : ℝ, κ₁ = 3 / 2 * κ₀ + 1 / V := ⟨_, rfl⟩
  have hκ₁0 : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  rw [← hκ₁] at hκ₁x
  obtain ⟨cv, hcv⟩ : ∃ cv : ℝ, cv = C / M * B ^ 2 + 1 / V := ⟨_, rfl⟩
  have hcv0 : 0 ≤ cv := by rw [hcv]; positivity
  have hci0 : ∀ i, 0 ≤ δ i * cv := fun i => mul_nonneg (hδ0 i) hcv0
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (∑ i ∈ Finset.range r, δ i * cv) + 4 * (1 / V) * (1 / B) :=
    ⟨_, rfl⟩
  have hS0 : 0 < S := by
    rw [hS]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hci0 i) (by positivity)
  have hcu : 1 ≤ c₀ * u := by
    have := mul_le_mul_of_nonneg_left hu₄ hc₀.le
    rwa [mul_one_div_cancel hc₀.ne'] at this
  have hVc : u ≤ c₀ * V := by
    have h1 : u ≤ u ^ 63 := le_self_pow₀ hu1 (by norm_num)
    calc u = u * 1 := (mul_one u).symm
      _ ≤ u * (c₀ * u) := mul_le_mul_of_nonneg_left hcu hu0.le
      _ ≤ u * (c₀ * u ^ 63) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hc₀.le) hu0.le
      _ = c₀ * u ^ 64 := by ring
      _ ≤ c₀ * V := mul_le_mul_of_nonneg_left hV64 hc₀.le
  have hVY : 1 / V ≤ m.im * B ^ 2 / u := by
    rw [div_le_div_iff₀ hV0 hu0, one_mul]
    calc u ≤ c₀ * V := hVc
      _ ≤ m.im * V := mul_le_mul_of_nonneg_right hY hV0.le
      _ ≤ m.im * B ^ 2 * V := mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_right hY0.le (one_le_pow₀ hB1)) hV0.le
  have hSle : S ≤ L₁ * m.im * B ^ 2 / u := by
    have hCM : C / M = C * m.im / u := by rw [hM]; field_simp
    have hsum' : ∑ i ∈ Finset.range r, δ i * cv = t r * cv := by rw [← Finset.sum_mul, hsum]
    have h1 : t r * cv ≤ 2 * L₀ * cv := mul_le_mul_of_nonneg_right htr hcv0
    have h2 : cv ≤ (C + 1) * m.im * B ^ 2 / u := by
      rw [hcv, hCM]
      calc C * m.im / u * B ^ 2 + 1 / V ≤ C * m.im / u * B ^ 2 + m.im * B ^ 2 / u := by linarith
        _ = (C + 1) * m.im * B ^ 2 / u := by ring
    have h3 : 4 * (1 / V) * (1 / B) ≤ 4 * (m.im * B ^ 2 / u) := by
      have h4 : 1 / B ≤ 1 := (div_le_one hB0).2 hB1
      calc 4 * (1 / V) * (1 / B) ≤ 4 * (1 / V) * 1 :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ ≤ 4 * (m.im * B ^ 2 / u) := by linarith
    calc S = t r * cv + 4 * (1 / V) * (1 / B) := by rw [hS, hsum']
      _ ≤ 2 * L₀ * ((C + 1) * m.im * B ^ 2 / u) + 4 * (m.im * B ^ 2 / u) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) h3
      _ = L₁ * m.im * B ^ 2 / u := by rw [hL₁]; ring
  -- the net
  have hη0 : (0 : ℝ) < 1 / (20 * B) := by positivity
  have hη1 : 1 / (20 * B) ≤ 1 / 20 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  obtain ⟨Net, hNc, hN1, hN⟩ := dirStage_netE kk hη0 (hη1.trans (by norm_num))
  have hNc' : (Net.card : ℝ) ≤ (120 * B) ^ kk := by
    refine hNc.trans_eq ?_
    congr 1
    field_simp
    norm_num
  -- the forms along the stage
  let A : EuclideanSpace ℝ (Fin kk) → ℕ → GridSpace (Site l) n Ωs → ℝ := fun y i ω =>
    Rq (st ω i) (colVec (q ω).1 y)
  let F : EuclideanSpace ℝ (Fin kk) → ℕ → GridSpace (Site l) n Ωs → ℝ := fun y i ω =>
    Fq (st ω i) (colVec (q ω).1 y)
  have hqi : ∀ i, Measurable[gridPast (k j + i)] q := fun i =>
    hq.mono (gridPast_mono (by omega)) le_rfl
  have hAFm : ∀ y, ∀ i ≤ r, Measurable[gridPast (k j + i)] (A y i) ∧
      Measurable[gridPast (k j + i)] (F y i) := fun y i hi => by
    have h1 := dirStage_meas E u γ 𝔟 ρ m g (stageCorrE' cr) k j hk hsE hmE hi
    have h2 := hqi i
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j + i)
    exact dirStage_form_meas (β := m.im ^ 2 * remVar γ (gridTime g (k j + i)))
      (fun ω => dirStage_run_beta E u γ 𝔟 ρ m g (stageCorrE' cr) k ω j (k j + i))
      (m := u / m.im)
      (fun ω => dirStage_run_m E u γ 𝔟 ρ m g (stageCorrE' cr) k ω j (k j + i))
      h1.2.1 h1.2.2 h2.fst y
  have hinv : ∀ i < r, ∀ ω, st (stageEst_put s₀ (k j + i) ω (drawAt ω (k j + i))) (i + 1) =
      st ω (i + 1) := fun i hi ω =>
    dirStage_st_inv E u γ 𝔟 ρ m g (stageCorrE' cr) k j s₀ hk hsE hmE hY0.ne' hi
      (by have := hrn i hi; omega) ω
  have hqput : ∀ i ω w, q (stageEst_put s₀ (k j + i) ω w) = q ω := fun i ω w =>
    Prod.ext (dirStage_agree s₀ (hqi i).fst ω w) (dirStage_agree s₀ (hqi i).snd ω w)
  have hprocA := fun y => dirStage_proc P s₀ (k₀ := k j) (r := r) (by rw [hkr]; exact hkjn)
    hbox hVi0.le (A y) (fun i hi => (hAFm y i hi).1)
    (fun i hi ω => by simp only [A, hinv i hi, hqput])
    (fun i => δ i * cv) hci0 (x := 1 / B) (by positivity)
  have hprocF := fun y => dirStage_proc P s₀ (k₀ := k j) (r := r) (by rw [hkr]; exact hkjn)
    hbox hVi0.le (F y) (fun i hi => (hAFm y i hi).2)
    (fun i hi ω => by simp only [F, hinv i hi, hqput])
    (fun i => δ i * cv) hci0 (x := 1 / B) (by positivity)
  rw [← hS] at hprocA hprocF
  let MA : EuclideanSpace ℝ (Fin kk) → GridSpace (Site l) n Ωs → ℕ → ℝ := fun y =>
    stageDir_M s₀ (k j) (stageDir_inc (k j) box (1 / V) (A y)) fun i => δ i * cv
  let MF : EuclideanSpace ℝ (Fin kk) → GridSpace (Site l) n Ωs → ℕ → ℝ := fun y =>
    stageDir_M s₀ (k j) (stageDir_inc (k j) box (1 / V) (F y)) fun i => δ i * cv
  -- the test off the failure of the martingales and the draws
  have hgood : ∀ ω ∈ Hist, (∀ i ≤ r, EdgeEndState (ds ω i) Cst (2 * B₀ + 1) u 𝔟) →
      (∀ i < r, drawAt ω (k j + i) ∈ box i) → (∀ y ∈ Net, ∀ i ≤ r, |MA y ω i| ≤ 1 / B) →
      (∀ y ∈ Net, ∀ i ≤ r, |MF y ω i| ≤ 1 / B) →
      dirTest 𝔟 (2 * C₂ + 6) f (ds ω) (fun i => gridTime g (k j + i) - gridTime g (k j)) (q ω)
        r := by
    intro ω hω hst hdr hMA hMF
    obtain ⟨hPo, hqq, hgr, hfour, hSn⟩ := hH ω hω
    rw [hds ω 0 (Nat.zero_le _)] at hgr hfour
    have hst' : ∀ i ≤ r, EdgeEndState (st ω i) Cst (2 * B₀ + 1) u 𝔟 := fun i hi =>
      hds ω i hi ▸ hst i hi
    have hmass : ∀ i ≤ r, ∀ a, 0 ≤ (st ω i).mass a := fun i hi a =>
      mul_nonneg (div_nonneg (hst' i hi).1.2.1.le (hst' i hi).1.1.le) (sq_nonneg _)
    have hnet : ∀ y ∈ Net, ∀ i ≤ r, |A y i ω - ∑ j, ((q ω).2 *ᵥ y) j ^ 2| ≤ 2 * (1 / B) ∧
        F y i ω ≤ Real.exp (-(t i / 2)) * f + (2 * C₂ + 5) := by
      intro y hy
      have hy2 : ∑ j, y j ^ 2 ≤ 1 := by
        have h1 := EuclideanSpace.norm_sq_eq y
        have h2 : ‖y‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) (hN1 y hy)
        rw [h1] at h2
        simpa only [Real.norm_eq_abs, sq_abs] using h2
      have hp1 : ∑ j, ((q ω).2 *ᵥ y) j ^ 2 ≤ 1 := (dirStage_contract hPo y).trans hy2
      have hp0 : 0 ≤ ∑ j, ((q ω).2 *ᵥ y) j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hSy : ∑ x, ((q ω).1 *ᵥ y) x ^ 2 ≤ u :=
        (hSn y).trans (mul_le_of_le_one_right hu0.le hy2)
      have hA00 : A y 0 ω = ∑ j, ((q ω).2 *ᵥ y) j ^ 2 := by
        have h0 := hst' 0 (Nat.zero_le _)
        exact dirStage_start (fun x => mul_nonneg h0.1.2.1.le (h0.1.2.2.1 x).le)
          (dirStage_ward (dirStage_base_sym m.im j hsE ω) hY0 (dirStage_root_of hY0 h0.1))
          hPo hgr y
      have hF00 : F y 0 ω ≤ f :=
        (hfour y).trans (mul_le_of_le_one_right hf0 (pow_le_one₀ hp0 hp1))
      refine dirStep_recursion (r := r) (A := fun i => A y i ω) (F := fun i => F y i ω)
        (MA := MA y ω) (MF := MF y ω)
        (mA := fun i => ∫ w, (box i).indicator (fun w =>
          A y (i + 1) (stageEst_put s₀ (k j + i) ω w) - A y i ω) w ∂stdGauss (Site l))
        (mF := fun i => ∫ w, (box i).indicator (fun w =>
          F y (i + 1) (stageEst_put s₀ (k j + i) ω w) - F y i ω) w ∂stdGauss (Site l))
        (δ := δ) (t := t) (B := B) (κ := κ₁) (T := 2 * L₀)
        ⟨rfl, rfl⟩ (fun i hi => ⟨hMA y hy i hi, hMF y hy i hi⟩) hA00 hp1 hF00
        (fun i hi => dirStage_Fq_nonneg (hmass i hi) _) (sub_self _)
        (fun i => by simp only [t, δ, ← add_assoc]; ring)
        (fun i => ⟨hδ0 i, (hδm i).trans hmesh3⟩) htm hκ₁0 hκ₁x (by linarith) hC₂0 hf hK3 ?_
      intro i hi hA32 hFB
      have hsti := hst' i hi.le
      have hF0 : 0 ≤ F y i ω := dirStage_Fq_nonneg (hmass i hi.le) _
      have hn : k j + i < n := by have := hrn i hi; omega
      obtain ⟨hv, hlt⟩ := dirStage_time g γ hn
      have hs0 : 0 ≤ gridTime g (k j + i) := PathWarm.tsEvent_time_nonneg g _
      have hs' : gridTime g (k j + i + 1) ≤ 60 * Real.log u :=
        (bgm_time_mono g (by have := hrn i hi; omega : k j + i + 1 ≤ k N)).trans_eq hkT
      have hsti' := dirStage_end_mono h𝔟 hCst1 hsti
      have hY1 : 1 / Cst' ≤ m.im := by
        have h1 : 1 ≤ c₀ * Cst' := by
          have := mul_le_mul_of_nonneg_left hCst2 hc₀.le
          rwa [mul_one_div_cancel hc₀.ne'] at this
        rw [div_le_iff₀ hCst'0]
        nlinarith
      have hY2 : m.im ≤ Cst' * Real.log u := by
        calc m.im ≤ C₀ * (2 + Real.log u) := hY'
          _ ≤ C₀ * (3 * Real.log u) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le
          _ = 3 * C₀ * Real.log u := by ring
          _ ≤ Cst' * Real.log u := mul_le_mul_of_nonneg_right hCst3 (by linarith)
      obtain ⟨ν₀, hν₀⟩ := Option.isSome_iff_exists.1
        (dirStage_some (H0 := stageBaseE m.im (stageCorrE' cr) ω (j + 1)) (E := E) (𝔪 := u)
          (γ := γ) (Y := m.im) (p := (gridX g γ (k j + i) ω, gridTime g (k j + i)))
          (o := stageRunE E u γ 𝔟 ρ m g (stageCorrE' cr) k ω j (k j + i))
          (fun x => lt_of_lt_of_le (by norm_num) (hsti.2.1 x).1))
      have hd0 : st ω i = baseData (stageBaseE m.im (stageCorrE' cr) ω (j + 1)) E u γ m.im
          (gridX g γ (k j + i) ω, gridTime g (k j + i)) ν₀ := by
        simp only [st, stageRunDataE, hν₀, Option.getD_some]
      have hsti'' : EdgeEndState (baseData (stageBaseE m.im (stageCorrE' cr) ω (j + 1)) E u γ
          m.im (gridX g γ (k j + i) ω, gridTime g (k j + i)) ν₀) Cst' (2 * B₀ + 1) u 𝔟 := by
        rw [← hd0]
        exact hsti'
      have hroot := dirStage_root_of hY0 hsti''.1
      have hX : ∀ w, st (stageEst_put s₀ (k j + i) ω w) (i + 1) =
          baseData (stageBaseE m.im (stageCorrE' cr) ω (j + 1)) E u γ m.im
            (gridX g γ (k j + i) ω + Real.sqrt (g.stepVarN γ (k j + i)) • w,
              gridTime g (k j + i + 1))
            ((baseStep (stageBaseE m.im (stageCorrE' cr) ω (j + 1)) E γ ρ
              (gridX g γ (k j + i) ω + Real.sqrt (g.stepVarN γ (k j + i)) • w,
                gridTime g (k j + i + 1)) ν₀).getD 0) := fun w => by
        have h := dirStage_st_put E u γ 𝔟 ρ m g (stageCorrE' cr) k j s₀ hk hsE hmE hY0.ne' hi
          hn ω w
        rw [hν₀] at h
        exact h
      obtain ⟨hn1, hn2, hn3, hn4, hn5⟩ := hmom u γ 𝔟 hu₁ hγ hγu h𝔟 h𝔟u l hlu hl'
        (stageBaseE m.im (stageCorrE' cr) ω (j + 1)) E m.im (dirStage_base_sym m.im j hsE ω) hE4
        hY1 hY2 (gridX g γ (k j + i) ω) (gridTime g (k j + i)) (gridTime g (k j + i + 1)) ν₀ hs0
        hlt hs' ((bgm_step_le_mesh g _).trans hmeshA) hroot ((q ω).1 *ᵥ y) hSy
        (g.stepVarN γ (k j + i)) ρ hv rfl (fun w => st (stageEst_put s₀ (k j + i) ω w) (i + 1))
        hX hsti''
      have hVi : ((l : ℝ) ^ 2) ^ (-(1 : ℝ)) = 1 / V := by
        rw [Real.rpow_neg_one, hVdef, one_div]
      rw [← hd0, hVi] at hn1 hn2 hn3 hn4 hn5
      have hAq : ∀ (ω' : GridSpace (Site l) n Ωs) (i' : ℕ), q ω' = q ω →
          A y i' ω' = Rq (st ω' i') (realVec ((q ω).1 *ᵥ y)) := fun ω' i' h => by
        simp only [A]
        rw [h]
        rfl
      have hFq : ∀ (ω' : GridSpace (Site l) n Ωs) (i' : ℕ), q ω' = q ω →
          F y i' ω' = Fq (st ω' i') (realVec ((q ω).1 *ᵥ y)) := fun ω' i' h => by
        simp only [F]
        rw [h]
        rfl
      have hA0' : A y i ω = Rq (st ω i) (realVec ((q ω).1 *ᵥ y)) := hAq ω i rfl
      have hF0' : F y i ω = Fq (st ω i) (realVec ((q ω).1 *ᵥ y)) := hFq ω i rfl
      have hAw : ∀ w, A y (i + 1) (stageEst_put s₀ (k j + i) ω w) =
          Rq (st (stageEst_put s₀ (k j + i) ω w) (i + 1)) (realVec ((q ω).1 *ᵥ y)) := fun w =>
        hAq _ _ (hqput i ω w)
      have hFw : ∀ w, F y (i + 1) (stageEst_put s₀ (k j + i) ω w) =
          Fq (st (stageEst_put s₀ (k j + i) ω w) (i + 1)) (realVec ((q ω).1 *ᵥ y)) := fun w =>
        hFq _ _ (hqput i ω w)
      have hn1' : ∀ w ∈ box i, |A y (i + 1) (stageEst_put s₀ (k j + i) ω w) - A y i ω| ≤ 1 / V ∧
          |F y (i + 1) (stageEst_put s₀ (k j + i) ω w) - F y i ω| ≤ 1 / V := fun w hw => by
        have h := hn1 w hw
        simpa only [hAw, hFw, hA0', hF0'] using h
      have hn2' : |∫ w, (box i).indicator (fun w =>
          A y (i + 1) (stageEst_put s₀ (k j + i) ω w) - A y i ω) w ∂stdGauss (Site l) -
          δ i * rateA (st ω i) (realVec ((q ω).1 *ᵥ y))| ≤ δ i * (1 / V) := by
        simpa only [hAw, hA0'] using hn2
      have hn3' : |∫ w, (box i).indicator (fun w =>
          (A y (i + 1) (stageEst_put s₀ (k j + i) ω w) - A y i ω) ^ 2) w ∂stdGauss (Site l) -
          δ i * brA (st ω i) (realVec ((q ω).1 *ᵥ y))| ≤ δ i * (1 / V) := by
        simpa only [hAw, hA0'] using hn3
      have hn4' : |∫ w, (box i).indicator (fun w =>
          F y (i + 1) (stageEst_put s₀ (k j + i) ω w) - F y i ω) w ∂stdGauss (Site l) -
          δ i * rateF (st ω i) (realVec ((q ω).1 *ᵥ y))| ≤ δ i * (1 / V) := by
        simpa only [hFw, hF0'] using hn4
      have hn5' : |∫ w, (box i).indicator (fun w =>
          (F y (i + 1) (stageEst_put s₀ (k j + i) ω w) - F y i ω) ^ 2) w ∂stdGauss (Site l) -
          δ i * brF (st ω i) (realVec ((q ω).1 *ᵥ y))| ≤ δ i * (1 / V) := by
        simpa only [hFw, hF0'] using hn5
      have hexp : Real.exp 1 ≤ u ^ κe := hue.trans (Real.self_le_rpow_of_one_le hu1 hκe1)
      have hΛ' : C * Real.log (u ^ κe) ^ 2 / Real.sqrt M = κ₀ := by
        rw [Real.log_rpow hu0, hκ₀, hC']
        ring
      obtain ⟨hr1, hr2, hr3, hr4⟩ := hrates l (st ω i) (u ^ κe) 𝔟 ((q ω).1 *ᵥ y) hexp
        (dirStage_endState hu1 hκe1 hκeP hsti)
      rw [hstm, hΛ'] at hr1 hr3
      rw [hstm] at hr2 hr4
      rw [← hA0'] at hr1
      rw [← hF0'] at hr2 hr4
      rw [← hA0', ← hF0'] at hr3
      have hCM : 0 ≤ C / M := by positivity
      have hF2 : F y i ω ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ hF0 hFB 2
      have hF1 : F y i ω ≤ B ^ 2 := hFB.trans (le_self_pow₀ hB1 two_ne_zero)
      have hsec : ∀ I R : ℝ, |I - δ i * R| ≤ δ i * (1 / V) → R ≤ C / M * B ^ 2 →
          I ≤ δ i * cv := fun I R h1 h2 => by
        have h3 := (abs_le.1 h1).2
        have h4 := mul_le_mul_of_nonneg_left h2 (hδ0 i)
        rw [hcv, mul_add]
        linarith
      refine ⟨⟨(hprocA y).2 ω i hi (hdr i hi) (fun w hw => (hn1' w hw).1)
        (hsec _ _ hn3' (hr2.trans (mul_le_mul_of_nonneg_left hF1 hCM))), ?_⟩,
        (hprocF y).2 ω i hi (hdr i hi) (fun w hw => (hn1' w hw).2)
        (hsec _ _ hn5' (hr4.trans (mul_le_mul_of_nonneg_left hF2 hCM))), ?_⟩
      · have h1 : |rateA (st ω i) (realVec ((q ω).1 *ᵥ y))| ≤ 3 / 2 * κ₀ :=
          hr1.trans ((mul_le_mul_of_nonneg_left hA32 hκ₀0).trans_eq (mul_comm _ _))
        have h2 := mul_le_mul_of_nonneg_left h1 (hδ0 i)
        have h3 := abs_sub_abs_le_abs_sub (∫ w, (box i).indicator (fun w =>
          A y (i + 1) (stageEst_put s₀ (k j + i) ω w) - A y i ω) w ∂stdGauss (Site l))
          (δ i * rateA (st ω i) (realVec ((q ω).1 *ᵥ y)))
        rw [abs_mul, abs_of_nonneg (hδ0 i)] at h3
        have h4 := h3.trans hn2'
        rw [hκ₁, mul_add]
        linarith
      · have h1 := dirStage_young hA32 hF0 hC0.le hκ₀7 hr3
        rw [← hC₂] at h1
        have h2 := (abs_le.1 hn4').2
        have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 hVi1) (hδ0 i)
        rw [mul_add] at h3
        linarith
    intro i hi
    have ht0 : 0 ≤ t i := sub_nonneg.2 (bgm_time_mono g (by omega))
    have hef : 0 ≤ Real.exp (-(t i / 2)) * f := mul_nonneg (Real.exp_pos _).le hf0
    have hef1 : Real.exp (-(t i / 2)) * f ≤ f :=
      mul_le_of_le_one_left hf0 (Real.exp_le_one_iff.2 (by linarith))
    obtain ⟨h1, h2⟩ := dirStage_sphere (hmass i hi) hPo hqq hη0 hη1 Net hN1 hN
      (a := 2 * (1 / B)) (f := Real.exp (-(t i / 2)) * f + (2 * C₂ + 5)) (by positivity)
      (by linarith) (by
        have h3 : Real.exp (-(t i / 2)) * f + (2 * C₂ + 5) ≤ B := by linarith
        have h4 : 8 * (1 / (20 * B)) * B = 2 / 5 := by field_simp; norm_num
        have h5 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (1 / (20 * B)) by positivity)
        linarith) (fun y hy => (hnet y hy i hi).1) (fun y hy => (hnet y hy i hi).2)
    rw [hds ω i hi, hBx]
    refine ⟨fun v => (h1 v).trans_eq (by ring), fun v => (h2 v).trans_eq ?_⟩
    simp only [t]
    ring
  -- the failure
  obtain ⟨cX, hcXd⟩ : ∃ cX : ℝ, cX = 1 / (8 * L₁) * (u / m.im) * 𝔟 ^ (-(4 * alExp)) :=
    ⟨_, rfl⟩
  have hcX : 1 ≤ cX ∧ cX ≤ V ^ 2 / 8 := by
    rw [hcXd, hB4]
    have h8 : 8 * L₁ * m.im * B ^ 4 ≤ u := by
      calc 8 * L₁ * m.im * B ^ 4 ≤ B * B ^ 4 := mul_le_mul_of_nonneg_right hYB (by positivity)
        _ = B ^ 5 := by ring
        _ ≤ B ^ 16 := pow_le_pow_right₀ hB1 (by norm_num)
        _ ≤ u := hB16
    constructor
    · have e : 1 / (8 * L₁) * (u / m.im) * (1 / B ^ 4) = u / (8 * L₁ * m.im * B ^ 4) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      linarith
    · have e1 : 1 / (8 * L₁) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      have e2 : u / m.im ≤ V ^ 2 := by
        calc u / m.im ≤ u / c₀ := div_le_div_of_nonneg_left hu0.le hc₀ hY
          _ = u * (1 / c₀) := by ring
          _ ≤ V * V := mul_le_mul huV (hu₄.trans huV) (by positivity) hV0.le
          _ = V ^ 2 := by ring
      have e3 : 1 / B ^ 4 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ hB1)
      calc 1 / (8 * L₁) * (u / m.im) * (1 / B ^ 4) ≤ 1 / 8 * V ^ 2 * 1 :=
            mul_le_mul (mul_le_mul e1 e2 (by positivity) (by norm_num)) e3 (by positivity)
              (by positivity)
        _ = V ^ 2 / 8 := by ring
  have hτ : ∀ i < r, (stdGauss (Site l)).real (box i)ᶜ ≤
      5898240 * (V * Real.exp (-(V ^ 2 / 4))) * δ i := by
    intro i hi
    have hn : k j + i < n := by have := hrn i hi; omega
    obtain ⟨hv, hlt⟩ := dirStage_time g γ hn
    have hvpos : 0 < g.stepVarN γ (k j + i) := by
      rw [hv, remVar, remVar, sub_pos]
      exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 (by linarith)) hγ
    have hγ1 : γ ≤ 1 := (le_mul_of_one_le_right hγ.le hu1).trans hγu
    have hvδ : g.stepVarN γ (k j + i) ≤ δ i :=
      (bgm_stepVar_le g hγ.le _).2.trans (mul_le_of_le_one_left (hδ0 i) hγ1)
    have hvV : g.stepVarN γ (k j + i) ≤ V ^ (-12 : ℝ) := (hvδ.trans (hδm i)).trans hmesh12
    refine (dirStage_tail (Site l) (Real.rpow_pos_of_pos hvpos _)).trans ?_
    rw [bgm_card, ← hVdef]
    exact (dirStage_tail_step hV1 hvpos hvV).trans
      (mul_le_mul_of_nonneg_left hvδ (by positivity))
  have hτsum : ∑ i ∈ Finset.range r, 5898240 * (V * Real.exp (-(V ^ 2 / 4))) * δ i ≤
      1 / 2 * Real.exp (-cX) := by
    rw [← Finset.mul_sum, hsum]
    have h1 : 5898240 * (V * Real.exp (-(V ^ 2 / 4))) * t r ≤
        5898240 * (V * Real.exp (-(V ^ 2 / 4))) * (2 * L₀) :=
      mul_le_mul_of_nonneg_left htr (by positivity)
    have h2 : Real.exp (-(V ^ 2 / 8)) ≤ Real.exp (-cX) :=
      Real.exp_le_exp.2 (by linarith [hcX.2])
    have h3 : 4 * 5898240 * L₀ * V ≤ Real.exp (V ^ 2 / 8) := by
      have e1 : 32 * 5898240 * L₀ ≤ V := hu₅.trans huV
      have e2 := Real.add_one_le_exp (V ^ 2 / 8)
      have e3 := mul_le_mul_of_nonneg_right e1 hV0.le
      linarith [sq V]
    have hE8 : 0 < Real.exp (-(V ^ 2 / 8)) := Real.exp_pos _
    have hE : Real.exp (-(V ^ 2 / 4)) = Real.exp (-(V ^ 2 / 8)) * Real.exp (-(V ^ 2 / 8)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hEE : Real.exp (V ^ 2 / 8) * Real.exp (-(V ^ 2 / 8)) = 1 := by
      rw [← Real.exp_add]
      simp
    have h4 : 4 * 5898240 * L₀ * V * Real.exp (-(V ^ 2 / 8)) ≤ 1 := by
      calc 4 * 5898240 * L₀ * V * Real.exp (-(V ^ 2 / 8)) ≤
            Real.exp (V ^ 2 / 8) * Real.exp (-(V ^ 2 / 8)) :=
            mul_le_mul_of_nonneg_right h3 hE8.le
        _ = 1 := hEE
    calc 5898240 * (V * Real.exp (-(V ^ 2 / 4))) * t r ≤
          5898240 * (V * Real.exp (-(V ^ 2 / 4))) * (2 * L₀) := h1
      _ = 1 / 2 * ((4 * 5898240 * L₀ * V * Real.exp (-(V ^ 2 / 8))) *
          Real.exp (-(V ^ 2 / 8))) := by rw [hE]; ring
      _ ≤ 1 / 2 * (1 * Real.exp (-(V ^ 2 / 8))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 hE8.le) (by norm_num)
      _ = 1 / 2 * Real.exp (-(V ^ 2 / 8)) := by ring
      _ ≤ 1 / 2 * Real.exp (-cX) := mul_le_mul_of_nonneg_left h2 (by norm_num)
  have hfail' := hfail u 𝔟 m.im S hu₃ h𝔟 h𝔟u hub hY0 hY' hS0 (by rw [← hB]; exact hSle) kk hkk
    hkk'
  rw [← hB] at hfail'
  have hfX : 4 * (Net.card : ℝ) * Real.exp (-(1 / B) ^ 2 / (2 * S)) ≤ 1 / 2 * Real.exp (-cX) := by
    have h1 : 4 * (Net.card : ℝ) * Real.exp (-(1 / B) ^ 2 / (2 * S)) ≤
        4 * (120 * B) ^ kk * Real.exp (-(1 / B) ^ 2 / (2 * S)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hNc' (by norm_num))
        (Real.exp_pos _).le
    have h2 : 1 / (4 * L₁) * (u / m.im) * 𝔟 ^ (-(4 * alExp)) = 2 * cX := by
      rw [hcXd]
      ring
    rw [h2] at hfail'
    have h3 : Real.exp (-(2 * cX)) = Real.exp (-cX) * Real.exp (-cX) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h4 : Real.exp (-cX) ≤ 1 / 2 := by
      have h5 : Real.exp (-cX) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith [hcX.1])
      have h6 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h7 : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
        rw [inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) h6
      rw [Real.exp_neg 1] at h5
      linarith
    calc 4 * (Net.card : ℝ) * Real.exp (-(1 / B) ^ 2 / (2 * S)) ≤
          4 * (120 * B) ^ kk * Real.exp (-(1 / B) ^ 2 / (2 * S)) := h1
      _ ≤ Real.exp (-(2 * cX)) := hfail'
      _ = Real.exp (-cX) * Real.exp (-cX) := h3
      _ ≤ 1 / 2 * Real.exp (-cX) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
  intro Ev hEv
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : ℝ, p₁ = 2 * Real.exp (-(1 / B) ^ 2 / (2 * S)) := ⟨_, rfl⟩
  rw [← hp₁] at hprocA hprocF
  obtain ⟨QA, hQA⟩ : ∃ QA : EuclideanSpace ℝ (Fin kk) → Set (GridSpace (Site l) n Ωs),
      QA = fun y => Ev ∩ {ω | ∃ i ≤ r, 1 / B ≤ |MA y ω i|} := ⟨_, rfl⟩
  obtain ⟨QF, hQF⟩ : ∃ QF : EuclideanSpace ℝ (Fin kk) → Set (GridSpace (Site l) n Ωs),
      QF = fun y => Ev ∩ {ω | ∃ i ≤ r, 1 / B ≤ |MF y ω i|} := ⟨_, rfl⟩
  obtain ⟨QD, hQD⟩ : ∃ QD : ℕ → Set (GridSpace (Site l) n Ωs),
      QD = fun i => Ev ∩ {ω | drawAt ω (k j + i) ∈ (box i)ᶜ} := ⟨_, rfl⟩
  have hQA1 : ∀ y, (gridMeasure P).real (QA y) ≤ p₁ * (gridMeasure P).real Ev := fun y => by
    rw [hQA]; exact (hprocA y).1 Ev hEv
  have hQF1 : ∀ y, (gridMeasure P).real (QF y) ≤ p₁ * (gridMeasure P).real Ev := fun y => by
    rw [hQF]; exact (hprocF y).1 Ev hEv
  have hQD1 : ∀ i < r, (gridMeasure P).real (QD i) ≤
      5898240 * (V * Real.exp (-(V ^ 2 / 4))) * δ i * (gridMeasure P).real Ev := fun i hi => by
    have hn : k j + i < n := by have := hrn i hi; omega
    have h := dirStage_draw_tail P hn (hbox i).compl
      (gridPast_mono (show k j ≤ k j + i by omega) _ hEv)
    rw [hQD]
    exact h.trans_le (mul_le_mul_of_nonneg_right (hτ i hi) measureReal_nonneg)
  have hsub : Ev ∩ (Hist ∩ {ω | (∀ i ≤ r, EdgeEndState (ds ω i) Cst (2 * B₀ + 1) u 𝔟) ∧
      ¬ dirTest 𝔟 (2 * C₂ + 6) f (ds ω) (fun i => gridTime g (k j + i) - gridTime g (k j)) (q ω)
        r}) ⊆ ((⋃ y ∈ Net, QA y) ∪ ⋃ y ∈ Net, QF y) ∪ ⋃ i ∈ Finset.range r, QD i := by
    rintro ω ⟨hωE, hωH, hω1, hω2⟩
    by_contra hcon
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, hQA, hQF, hQD, Finset.mem_range,
      Set.mem_inter_iff, Set.mem_ofPred_eq, not_and, not_le, Set.mem_compl_iff, not_not] at hcon
    obtain ⟨⟨h1, h2⟩, h3⟩ := hcon
    exact hω2 (hgood ω hωH hω1 (fun i hi => h3 i hi hωE)
      (fun y hy i hi => (h1 y hy hωE i hi).le) (fun y hy i hi => (h2 y hy hωE i hi).le))
  have hbound : (gridMeasure P).real (((⋃ y ∈ Net, QA y) ∪ ⋃ y ∈ Net, QF y) ∪
      ⋃ i ∈ Finset.range r, QD i) ≤ Real.exp (-cX) * (gridMeasure P).real Ev := by
    have h1 : (gridMeasure P).real (⋃ y ∈ Net, QA y) ≤
        Net.card * (p₁ * (gridMeasure P).real Ev) :=
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y _ =>
        hQA1 y).trans_eq (nsmul_eq_mul _ _))
    have h2 : (gridMeasure P).real (⋃ y ∈ Net, QF y) ≤
        Net.card * (p₁ * (gridMeasure P).real Ev) :=
      (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun y _ =>
        hQF1 y).trans_eq (nsmul_eq_mul _ _))
    have h3 : (gridMeasure P).real (⋃ i ∈ Finset.range r, QD i) ≤
        1 / 2 * Real.exp (-cX) * (gridMeasure P).real Ev := by
      refine ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun i hi =>
        hQD1 i (Finset.mem_range.1 hi))).trans ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hτsum measureReal_nonneg
    have h4 := mul_le_mul_of_nonneg_right hfX
      (measureReal_nonneg (μ := gridMeasure P) (s := Ev))
    have h5 := (measureReal_union_le (μ := gridMeasure P) (⋃ y ∈ Net, QA y) (⋃ y ∈ Net, QF y))
    rw [hp₁] at h1 h2
    refine (measureReal_union_le _ _).trans ?_
    linarith
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal (measure_ne_top _ _), ← ofReal_measureReal (measure_ne_top _ Ev),
    ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [hcXd] at hbound
  exact ENNReal.ofReal_le_ofReal hbound

end AndersonEdge
