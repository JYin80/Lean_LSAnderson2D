module

public import Anderson2D.Stage.ConjActiveStart
public import Anderson2D.Stage.PassDiagTests
public import Anderson2D.Grid.Refine
public import Anderson2D.Grid.Param
public import Anderson2D.Grid.Maximal
public import Anderson2D.Grid.Chaos

/-!
# The trace estimate with frozen weights: windows and tests

The probability part of §14.6 for the Hilbert cap (14.14) [wa:trace]. The matrix `M` of the trace
estimate is stable under small changes of the state (`conjActiveProb_near`), so the estimate on a
coarse grid with polynomially many nodes gives it on every finer grid, for a random base matrix that
is measurable at the start of the window. The windows of a stage form a test family
(`conjActiveProb_prob`), and on the tests the caps `L₁` along the stage and `L_s/2` at its end
follow from the bounds (14.2) [wa:ordinary] and the row test (14.12) [wa:decline] at the earlier
nodes (`conjActiveProb_path`). -/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l]

/-! ### Operator bounds -/

/-- The operator bound is monotone in the bound. -/
private theorem cp_op_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (hst : s ≤ t) (hs : 0 ≤ s)
    (h : OpNormLe M s) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### States close to a state of the guard -/

section Near

open scoped Matrix.Norms.L2Operator

omit [NeZero l] in
/-- `X = Y − XDY` with `‖D‖‖Y‖ ≤ 1/5` gives `‖X‖ ≤ 5‖Y‖/4`. -/
private theorem cp_neumann [NeZero l] {X Y D : Matrix (Site l) (Site l) ℂ}
    (h : X = Y - X * (D * Y)) (hD : ‖D‖ * ‖Y‖ ≤ 1 / 5) : ‖X‖ ≤ 5 / 4 * ‖Y‖ := by
  have h1 : ‖X‖ ≤ ‖Y‖ + ‖X‖ * (‖D‖ * ‖Y‖) := by
    calc ‖X‖ = ‖Y - X * (D * Y)‖ := by rw [← h]
      _ ≤ ‖Y‖ + ‖X * (D * Y)‖ := norm_sub_le _ _
      _ ≤ _ := by
        gcongr
        exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _)
          (norm_nonneg _))
  have := mul_le_mul_of_nonneg_left hD (norm_nonneg X)
  linarith

/-- The perturbation of the conjugated inverse of a matrix under a diagonal shift. -/
private theorem cp_pert {A B : Matrix (Site l) (Site l) ℂ} {δ : Site l → ℂ}
    (hA : IsUnit A.det) (hB : IsUnit B.det) (hAB : B = A + diagonal δ) (φ r : Site l → ℝ)
    (hr : ∀ x, 0 < r x) :
    let L := diagonal (fun x => ((Real.exp (φ x) * r x : ℝ) : ℂ))
    let S := diagonal (fun x => ((Real.exp (-φ x) * r x : ℝ) : ℂ))
    L * B⁻¹ * S = L * A⁻¹ * S -
      L * B⁻¹ * S * (diagonal (fun x => (((r x ^ 2)⁻¹ : ℝ) : ℂ) * δ x) * (L * A⁻¹ * S)) := by
  intro L S
  have hG : B⁻¹ = A⁻¹ - B⁻¹ * diagonal δ * A⁻¹ := by
    have e : B⁻¹ * (A + diagonal δ) * A⁻¹ = A⁻¹ := by
      rw [← hAB, Matrix.nonsing_inv_mul _ hB, Matrix.one_mul]
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc B⁻¹ A, Matrix.mul_nonsing_inv _ hA,
      Matrix.mul_one] at e
    exact eq_sub_of_add_eq e
  have hS : S * (diagonal (fun x => (((r x ^ 2)⁻¹ : ℝ) : ℂ) * δ x) * L) = diagonal δ := by
    simp only [S, L, diagonal_mul_diagonal]
    congr 1
    funext x
    have hx : ((Real.exp (-φ x) : ℝ) : ℂ) * ((Real.exp (φ x) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
    have hr0 : ((r x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hr x).ne'
    push_cast at hx ⊢
    field_simp
    linear_combination (δ x) * hx
  calc L * B⁻¹ * S = L * (A⁻¹ - B⁻¹ * diagonal δ * A⁻¹) * S := by rw [← hG]
    _ = L * A⁻¹ * S - L * B⁻¹ * (S * (diagonal (fun x => (((r x ^ 2)⁻¹ : ℝ) : ℂ) * δ x) * L)) *
        A⁻¹ * S := by
        rw [hS]
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by simp only [Matrix.mul_assoc]

/-- Entries are bounded by the operator norm. -/
private theorem cp_entry (M : Matrix (Site l) (Site l) ℂ) (a b : Site l) : ‖M a b‖ ≤ ‖M‖ := by
  have h := (lateSmoothSteps_opNormLe_iff (A := M) (norm_nonneg M)).2 le_rfl (Pi.single b 1)
  have h1 : ∑ x, ‖(Pi.single b (1 : ℂ) : Site l → ℂ) x‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single b (fun x _ hx => by simp [hx]) (by simp)]
    simp
  rw [h1, mul_one] at h
  have h2 : ‖M a b‖ ^ 2 ≤ ∑ x, ‖(M *ᵥ Pi.single b 1) x‖ ^ 2 := by
    have e : (M *ᵥ Pi.single b 1) a = M a b := by simp
    rw [← e]
    exact Finset.single_le_sum (f := fun x => ‖(M *ᵥ Pi.single b 1) x‖ ^ 2)
      (fun x _ => sq_nonneg _) (Finset.mem_univ a)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (h2.trans h)

/-- Entries at most `e` give the operator bound `l²e`. -/
private theorem cp_op_entry {M : Matrix (Site l) (Site l) ℂ} {e : ℝ} (he : 0 ≤ e)
    (h : ∀ a b, ‖M a b‖ ≤ e) : ‖M‖ ≤ (l : ℝ) ^ 2 * e := by
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card]
    ring
  refine (lateSmoothSteps_opNormLe_iff (by positivity)).1 fun v => ?_
  have h1 : ∀ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ e ^ 2 * ((l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2) := fun a => by
    have h2 : ‖(M *ᵥ v) a‖ ≤ e * ∑ b, ‖v b‖ := by
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h a b) (norm_nonneg _)
    have h3 : (∑ b, ‖v b‖) ^ 2 ≤ (l : ℝ) ^ 2 * ∑ b, ‖v b‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Site l)))
        (f := fun b => ‖v b‖)
      rwa [Finset.card_univ, hcard] at this
    calc ‖(M *ᵥ v) a‖ ^ 2 ≤ (e * ∑ b, ‖v b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ = e ^ 2 * (∑ b, ‖v b‖) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (sq_nonneg _)
  refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  ring

/-- `‖G‖ ≤ V²` at a positive solution with `β⁻¹ ≤ V` and field cap `V`. -/
private theorem cp_G_le {d : RespData l} (hd : RootState d) {V : ℝ} (hV : 0 ≤ V)
    (hβ : d.β⁻¹ ≤ V) (hcap : FieldCap d V) : ‖d.G‖ ≤ V ^ 2 := by
  obtain ⟨hβ0, -, H, E, -, hroot, -⟩ := id hd
  have hy : ∀ x, 0 < d.y x := fun x => hroot.2.2 x
  have hC : ‖d.C‖ ≤ 1 := (lateSmoothSteps_opNormLe_iff zero_le_one).1 (conjActiveCol_contract d hd)
  set D : Matrix (Site l) (Site l) ℂ :=
    diagonal fun x => (((Real.sqrt (d.β * d.y x))⁻¹ : ℝ) : ℂ) with hD
  have hs : ∀ x, 0 < Real.sqrt (d.β * d.y x) := fun x => Real.sqrt_pos.2 (mul_pos hβ0 (hy x))
  have hG : d.G = D * d.C * D := by
    ext a b
    simp only [hD, mul_diagonal, diagonal_mul, RespData.C, of_apply]
    have e1 : ∀ x, ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) ≠ 0 := fun x =>
      Complex.ofReal_ne_zero.2 (hs x).ne'
    have e2 : ∀ x, ((Real.sqrt (d.β * d.y x) : ℝ) : ℂ) =
        ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) := fun x => by
      rw [Real.sqrt_mul hβ0.le]; push_cast; ring
    have e3 : (d.β : ℂ) = ((Real.sqrt d.β : ℝ) : ℂ) * ((Real.sqrt d.β : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hβ0.le]
    have h1 := e1 a
    have h2 := e1 b
    push_cast
    rw [e2] at h1 h2 ⊢
    rw [e2 b, e3]
    have := left_ne_zero_of_mul h1
    have := right_ne_zero_of_mul h1
    have := right_ne_zero_of_mul h2
    field_simp
  have hDn : ‖D‖ ≤ V := by
    rw [hD, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg hV).2 fun x => ?_
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hs x).le)]
    have hV0 : 0 < V := lt_of_lt_of_le (inv_pos.2 hβ0) hβ
    refine inv_le_of_inv_le₀ hV0 (Real.le_sqrt_of_sq_le ?_)
    have h1 := hcap x
    have h2 : 1 / d.y x ≤ V := by linarith [norm_nonneg (d.ν x)]
    have h3 : V⁻¹ ≤ d.β := inv_le_of_inv_le₀ hβ0 hβ
    have h4 : V⁻¹ ≤ d.y x := inv_le_of_inv_le₀ (hy x) (by rwa [one_div] at h2)
    calc V⁻¹ ^ 2 = V⁻¹ * V⁻¹ := sq _
      _ ≤ d.β * d.y x := mul_le_mul h3 h4 (inv_nonneg.2 hV) hβ0.le
  calc ‖d.G‖ = ‖D * d.C * D‖ := by rw [← hG]
    _ ≤ ‖D‖ * ‖d.C‖ * ‖D‖ := (norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ V * 1 * V := by gcongr
    _ = V ^ 2 := by ring

set_option maxHeartbeats 1000000 in
-- the proof has many hypotheses in context
/-- A state at distance `V^{−37}` from a state of the domain with `‖Q‖ ≤ 1/4`, `β⁻¹ ≤ V` and field
cap `V` lies in the domain, the root field changes by at most `V^{−1}`, and `‖M‖` grows by the
factor `5/4` at most, for every frozen exponent and scale (§14.6, the states between two nodes of
the trace estimate). -/
theorem conjActiveProb_near : ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ V : ℝ) (p q : (Site l → ℝ) × ℝ),
    RealSym H0 → 0 < γ → γ ≤ 1 → V₀ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ p.2 → 0 ≤ q.2 →
    (remVar γ p.2)⁻¹ ≤ V → p ∈ rootDomain' H0 E γ →
    OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4) →
    FieldCap (stateData' H0 E γ p) V → ‖q.1 - p.1‖ + |q.2 - p.2| ≤ V ^ (-37 : ℝ) →
    q ∈ rootDomain' H0 E γ ∧ (∀ x, ‖rootField' H0 E γ q x - rootField' H0 E γ p x‖ ≤ V⁻¹) ∧
      ∀ (φ r : Site l → ℝ) (L : ℝ), (∀ x, 0 < r x) → (∀ x, V⁻¹ ≤ r x ^ 2) → 0 ≤ L → L ≤ V →
        OpNormLe (conjActiveDil_M (stateData' H0 E γ p) φ r) L →
        OpNormLe (conjActiveDil_M (stateData' H0 E γ q) φ r) (5 / 4 * L) := by
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := stb_branch_ex
  refine ⟨2 * (4000 / 3) ^ 2, by norm_num, ?_⟩
  intro l _ H0 E γ V p q hH hγ hγ1 hV₀ hlV hp0 hq0 hβV hp hQ hcap hpq
  have hV1 : 1 ≤ V := le_trans (by norm_num) hV₀
  have hV0 : 0 < V := by linarith
  have hVn : ∀ n : ℕ, V ^ (-(n : ℝ)) = (V ^ n)⁻¹ := fun n => by
    rw [Real.rpow_neg hV0.le, Real.rpow_natCast]
  have h18 : V ^ (-18 : ℝ) = (V ^ 18)⁻¹ := by exact_mod_cast hVn 18
  have h37 : V ^ (-37 : ℝ) = (V ^ 37)⁻¹ := by exact_mod_cast hVn 37
  obtain ⟨q0, hq0'⟩ := conjActiveDil_root hH hγ hp
  have hroot := hq0'.1
  have hdp := conjActiveDil_rootState hH hγ hp
  set βp := remVar γ p.2 with hβp
  set βq := remVar γ q.2 with hβq
  have hβp0 : 0 < βp := mul_pos hγ (Real.exp_pos _)
  have hβq0 : 0 < βq := mul_pos hγ (Real.exp_pos _)
  set c : ℝ := 3 / 4000 with hc
  have hcv : (1 : ℝ) / (1000 * (4 / 3)) = c := by norm_num [hc]
  set ρ := c * (V ^ 18)⁻¹ with hρ
  have hc0 : 0 < c := by norm_num [hc]
  have hρ0 : 0 < ρ := by positivity
  have hinv : InvBound (branchData' H0 (1 / γ) E γ (fun _ => rootField' H0 E γ p) p) (4 / 3) := by
    obtain ⟨h1, h2⟩ := stp_invCap hQ
    exact (invBound_iff_opNormLe _ (4 / 3) (div_pos hβp0 (one_div_pos.2 hγ)) hroot.2.2).2 ⟨h1, h2⟩
  obtain ⟨hB, hpU, hνp, hst, -, -⟩ := hbr l H0 E γ V ρ p (rootField' H0 E γ p) hH hγ hlV hβV
    hroot hinv hcap hρ0 (by rw [hcv, h18])
  -- the size of the step against `ρ`
  have hη : V ^ (-37 : ℝ) * V ≤ ρ / 2 / 2 := by
    rw [h37, hρ]
    have e : (V ^ 37)⁻¹ * V = (V ^ 18)⁻¹ * (V ^ 18)⁻¹ := by field_simp
    rw [e]
    have h1 : (V ^ 18)⁻¹ ≤ V⁻¹ := inv_anti₀ hV0 (le_self_pow₀ hV1 (by norm_num))
    have h2 : V⁻¹ ≤ (2 * (4000 / 3) ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hV₀
    have h3 : (2 * (4000 / 3) ^ 2 : ℝ)⁻¹ ≤ c / 4 := by norm_num [hc]
    have h4 : 0 < (V ^ 18)⁻¹ := by positivity
    nlinarith
  have hη0 : 0 < V ^ (-37 : ℝ) := Real.rpow_pos_of_pos hV0 _
  have hη1 : V ^ (-37 : ℝ) ≤ V ^ (-37 : ℝ) * V := le_mul_of_one_le_right hη0.le hV1
  have hqU : q ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| <
      1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) * ρ} := by
    refine lt_of_le_of_lt hpq ?_
    rw [hcv, h18, ← hρ, h37, hρ]
    have e : (V ^ 37)⁻¹ = (V ^ 18)⁻¹ * (V ^ 18)⁻¹ * V⁻¹ := by field_simp
    rw [e]
    have h2 : V⁻¹ ≤ (2 * (4000 / 3) ^ 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hV₀
    have h3 : (2 * (4000 / 3) ^ 2 : ℝ)⁻¹ < c * c := by norm_num [hc]
    have h4 : 0 < (V ^ 18)⁻¹ * (V ^ 18)⁻¹ := by positivity
    nlinarith
  obtain ⟨-, hνq⟩ := hst q hqU
  set νq : Site l → ℂ := (baseStep H0 E γ ρ q (rootField' H0 E γ p)).getD 0 with hνqd
  set νp := rootField' H0 E γ p with hνpd
  have hrootq : IsPositiveRoot (respHam' H0 q.1) E βq νq := hB.2.2 q hqU
  -- the diagonal shift
  set δ : Site l → ℂ := fun x => (((q.1 x : ℝ) : ℂ) - ((p.1 x : ℝ) : ℂ)) -
    (((βq : ℝ) : ℂ) * νq x - ((βp : ℝ) : ℂ) * νp x) with hδ
  have hAB : fieldPencil (respHam' H0 q.1) E βq νq =
      fieldPencil (respHam' H0 p.1) E βp νp + diagonal δ := by
    ext i j
    simp only [hδ, fieldPencil, respHam', Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, diagonal_apply]
    split_ifs with hij
    · simp
      ring
    · simp
  have hβp1 : βp ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hp0)
    rw [hβp, remVar]
    nlinarith [Real.exp_pos (-p.2)]
  have hβq1 : βq ≤ 1 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 hq0)
    rw [hβq, remVar]
    nlinarith [Real.exp_pos (-q.2)]
  have hexp : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
    intro a b ha hab
    have h1 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]; ring_nf
    have h2 := Real.add_one_le_exp (-(b - a))
    have h3 := Real.exp_le_one_iff.2 (neg_nonpos.2 ha)
    have h4 := Real.exp_pos (-a)
    have h5 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [h1]
    nlinarith
  have hβd : |βq - βp| ≤ |q.2 - p.2| := by
    rcases le_total p.2 q.2 with h | h
    · rw [abs_of_nonpos, abs_of_nonneg (sub_nonneg.2 h)]
      · have h1 := hexp _ _ hp0 h
        have h2 : Real.exp (-q.2) ≤ Real.exp (-p.2) := Real.exp_le_exp.2 (by linarith)
        simp only [hβp, hβq, remVar]
        nlinarith
      · have h2 : Real.exp (-q.2) ≤ Real.exp (-p.2) := Real.exp_le_exp.2 (by linarith)
        simp only [hβp, hβq, remVar]
        nlinarith
    · rw [abs_of_nonneg, abs_of_nonpos (sub_nonpos.2 h)]
      · have h1 := hexp _ _ hq0 h
        have h2 : Real.exp (-p.2) ≤ Real.exp (-q.2) := Real.exp_le_exp.2 (by linarith)
        simp only [hβp, hβq, remVar]
        nlinarith
      · have h2 : Real.exp (-p.2) ≤ Real.exp (-q.2) := Real.exp_le_exp.2 (by linarith)
        simp only [hβp, hβq, remVar]
        nlinarith
  have hνpV : ∀ x, ‖νp x‖ ≤ V := fun x => by
    have h1 := hcap x
    have h2 : 0 < 1 / (stateData' H0 E γ p).y x := one_div_pos.2 (hroot.2.2 x)
    have h3 : ‖(stateData' H0 E γ p).ν x‖ = ‖νp x‖ := rfl
    linarith
  have hδn : ∀ x, ‖δ x‖ ≤ ρ := fun x => by
    have e : δ x = (((q.1 x - p.1 x : ℝ)) : ℂ) - (((βq : ℝ) : ℂ) * (νq x - νp x) +
        ((βq - βp : ℝ) : ℂ) * νp x) := by
      simp only [hδ]; push_cast; ring
    rw [e]
    have h1 : ‖(((q.1 x - p.1 x : ℝ)) : ℂ)‖ ≤ ‖q.1 - p.1‖ := by
      rw [Complex.norm_real]
      exact norm_le_pi_norm (q.1 - p.1) x
    have h2 : ‖((βq : ℝ) : ℂ) * (νq x - νp x)‖ ≤ ρ / 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hβq0.le]
      calc βq * ‖νq x - νp x‖ ≤ 1 * (ρ / 2) :=
            mul_le_mul hβq1 (hνq x) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have h3 : ‖((βq - βp : ℝ) : ℂ) * νp x‖ ≤ |q.2 - p.2| * V := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul hβd (hνpV x) (norm_nonneg _) (abs_nonneg _)
    refine (norm_sub_le _ _).trans ((add_le_add h1 (norm_add_le _ _)).trans ?_)
    have h4 : ‖q.1 - p.1‖ + |q.2 - p.2| * V ≤ V ^ (-37 : ℝ) * V := by
      have h5 := mul_le_mul_of_nonneg_right hpq hV0.le
      have h6 := le_mul_of_one_le_right (norm_nonneg (q.1 - p.1)) hV1
      nlinarith
    linarith
  have hρV : ρ * V ^ 7 * 7 ≤ 1 / 4 := by
    rw [hρ]
    have e : (V ^ 18)⁻¹ * V ^ 7 = (V ^ 11)⁻¹ := by field_simp
    have h1 : (V ^ 11)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hV1)
    calc c * (V ^ 18)⁻¹ * V ^ 7 * 7 = c * 7 * ((V ^ 18)⁻¹ * V ^ 7) := by ring
      _ ≤ c * 7 * 1 := by rw [e]; gcongr
      _ ≤ 1 / 4 := by norm_num [hc]
  have hρk : ∀ k ≤ (7 : ℕ), ρ * V ^ k ≤ 1 / 28 := fun k hk => by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 hk) hρ0.le
    linarith
  have hdiag : ∀ (r : Site l → ℝ), (∀ x, 0 < r x) → (∀ x, V⁻¹ ≤ r x ^ 2) →
      ‖(diagonal (fun x => (((r x ^ 2)⁻¹ : ℝ) : ℂ) * δ x) : Matrix (Site l) (Site l) ℂ)‖ ≤
        V * ρ := by
    intro r hr hrV
    rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun x => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul (inv_le_of_inv_le₀ (by have := hr x; positivity) (hrV x)) (hδn x)
      (norm_nonneg _) hV0.le
  set Gp := (fieldPencil (respHam' H0 p.1) E βp νp)⁻¹ with hGp
  set Gq := (fieldPencil (respHam' H0 q.1) E βq νq)⁻¹ with hGq
  have hGpn : ‖Gp‖ ≤ V ^ 2 := cp_G_le hdp hV0.le hβV hcap
  have hP1 := cp_pert hroot.1 hrootq.1 hAB (fun _ => 0) (fun _ => 1) fun _ => one_pos
  simp only [neg_zero, Real.exp_zero, one_mul, Complex.ofReal_one, diagonal_one,
    Matrix.mul_one, one_pow, inv_one] at hP1
  rw [← hGp, ← hGq] at hP1
  have hδd : ‖(diagonal δ : Matrix (Site l) (Site l) ℂ)‖ ≤ ρ := by
    rw [Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hρ0.le).2 hδn
  have hGqn : ‖Gq‖ ≤ 5 / 4 * V ^ 2 := by
    refine (cp_neumann hP1 ?_).trans (by gcongr)
    calc ‖(diagonal δ : Matrix (Site l) (Site l) ℂ)‖ * ‖Gp‖ ≤ ρ * V ^ 2 := by gcongr
      _ ≤ 1 / 5 := (hρk 2 (by norm_num)).trans (by norm_num)
  have hGd : ‖Gq - Gp‖ ≤ 5 / 4 * V ^ 4 * ρ := by
    have e : Gq - Gp = -(Gq * (diagonal δ * Gp)) := by
      nth_rewrite 1 [hP1]
      abel
    rw [e, norm_neg]
    calc ‖Gq * (diagonal δ * Gp)‖ ≤ ‖Gq‖ * (‖(diagonal δ : Matrix (Site l) (Site l) ℂ)‖ * ‖Gp‖) :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 5 / 4 * V ^ 2 * (ρ * V ^ 2) := by gcongr
      _ = _ := by ring
  -- the gap at `q`
  have hQd : ‖analyticQ Gq βq - analyticQ Gp βp‖ ≤ 1 / 4 := by
    have hent : ∀ a b, ‖(analyticQ Gq βq - analyticQ Gp βp) a b‖ ≤ 7 * V ^ 6 * ρ := fun a b => by
      simp only [Matrix.sub_apply, analyticQ, of_apply]
      have e : ((βq : ℝ) : ℂ) * Gq a b ^ 2 - ((βp : ℝ) : ℂ) * Gp a b ^ 2 =
          ((βq : ℝ) : ℂ) * ((Gq - Gp) a b * (Gq a b + Gp a b)) +
            ((βq - βp : ℝ) : ℂ) * Gp a b ^ 2 := by
        rw [Matrix.sub_apply]; push_cast; ring
      rw [e]
      have h1 : ‖((βq : ℝ) : ℂ) * ((Gq - Gp) a b * (Gq a b + Gp a b))‖ ≤
          1 * ((5 / 4 * V ^ 4 * ρ) * (5 / 4 * V ^ 2 + V ^ 2)) := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hβq0.le]
        gcongr
        · exact (cp_entry _ a b).trans hGd
        · exact (norm_add_le _ _).trans (add_le_add ((cp_entry _ a b).trans hGqn)
            ((cp_entry _ a b).trans hGpn))
      have h2 : ‖((βq - βp : ℝ) : ℂ) * Gp a b ^ 2‖ ≤ (ρ / 4) * V ^ 6 := by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have h3 : |βq - βp| ≤ ρ / 4 := by
          have := norm_nonneg (q.1 - p.1)
          linarith
        have h4 : ‖Gp a b‖ ^ 2 ≤ V ^ 6 := by
          calc ‖Gp a b‖ ^ 2 ≤ (V ^ 2) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) ((cp_entry _ a b).trans hGpn) 2
            _ = V ^ 4 := by ring
            _ ≤ V ^ 6 := pow_le_pow_right₀ hV1 (by norm_num)
        exact mul_le_mul h3 h4 (by positivity) (by positivity)
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
      have : 0 < V ^ 6 * ρ := by positivity
      nlinarith
    refine (cp_op_entry (by positivity) hent).trans ?_
    calc (l : ℝ) ^ 2 * (7 * V ^ 6 * ρ) ≤ V * (7 * V ^ 6 * ρ) := by gcongr
      _ = ρ * V ^ 7 * 7 := by ring
      _ ≤ _ := hρV
  have hgap : OpNormLe (analyticQ Gq βq) (1 / 2) := by
    rw [lateSmoothSteps_opNormLe_iff (by norm_num)] at hQ ⊢
    have e : analyticQ Gq βq = analyticQ Gp βp + (analyticQ Gq βq - analyticQ Gp βp) := by abel
    rw [e]
    have hQ' : ‖analyticQ Gp βp‖ ≤ 1 / 4 := hQ
    exact (norm_add_le _ _).trans (by linarith)
  obtain ⟨hqd, hqν⟩ := rootField_eq' hH (q := 1 / 2) ⟨hrootq, by norm_num, by norm_num, hgap⟩ hγ
  refine ⟨hqd, fun x => ?_, ?_⟩
  · rw [hqν]
    refine (hνq x).trans ?_
    have h1 := hρk 1 (by norm_num)
    rw [pow_one] at h1
    rw [← one_div, le_div_iff₀ hV0]
    nlinarith
  · intro φ r L hr hrV hL hLV hM
    rw [lateSmoothSteps_opNormLe_iff hL] at hM
    rw [lateSmoothSteps_opNormLe_iff (by positivity)]
    have hPM := cp_pert hroot.1 hrootq.1 hAB φ r hr
    have eq1 : conjActiveDil_M (stateData' H0 E γ q) φ r =
        diagonal (fun x => ((Real.exp (φ x) * r x : ℝ) : ℂ)) * Gq *
          diagonal (fun x => ((Real.exp (-φ x) * r x : ℝ) : ℂ)) := by
      have e : (stateData' H0 E γ q).G = Gq := by
        change (fieldPencil (respHam' H0 q.1) E βq (rootField' H0 E γ q))⁻¹ = _
        rw [hqν]
      rw [conjActiveDil_M, e]
    have eq2 : conjActiveDil_M (stateData' H0 E γ p) φ r =
        diagonal (fun x => ((Real.exp (φ x) * r x : ℝ) : ℂ)) * Gp *
          diagonal (fun x => ((Real.exp (-φ x) * r x : ℝ) : ℂ)) := rfl
    rw [eq1]
    rw [eq2] at hM
    refine (cp_neumann hPM ?_).trans (by gcongr)
    calc _ ≤ V * ρ * V := by
          refine mul_le_mul (hdiag r hr hrV) (hM.trans hLV) (norm_nonneg _) (by positivity)
      _ = ρ * V ^ 2 := by ring
      _ ≤ 1 / 5 := (hρk 2 (by norm_num)).trans (by norm_num)

end Near

/-! ### A coarse grid with polynomially many nodes -/

section Coarse

/-- A grid contains a coarse grid through two prescribed nodes `a ≤ b` which ends at `b`, whose mesh
is at most `3h` and whose number of nodes is of order `s_b/h`, such that every node `i ≤ b` follows
a coarse node within time `2h`. -/
theorem conjActiveProb_coarse {n : ℕ} (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) (hbn : b ≤ n)
    {h : ℝ} (hh : 0 < h) (hmesh : g.mesh ≤ h) :
    ∃ (nc : ℕ) (gc : GridNodes nc) (e : Fin (nc + 1) → Fin (n + 1)) (k₀ : Fin (nc + 1)),
      gc.Embeds g e ∧ (e k₀ : ℕ) = a ∧ (e (Fin.last nc) : ℕ) = b ∧ gc.mesh ≤ 3 * h ∧
      (nc : ℝ) ≤ gridTime g b / h + 3 ∧
      ∀ i, a ≤ i → i ≤ b → ∃ t : Fin (nc + 1), k₀ ≤ t ∧ (e t : ℕ) ≤ i ∧
        gridTime g i - gridTime g (e t) ≤ 2 * h := by
  classical
  have htime : ∀ i : Fin (n + 1), gridTime g i = g.time i := fun i => by
    simp only [gridTime]
    congr 1
    ext
    exact min_eq_left (Nat.lt_succ_iff.1 i.isLt)
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  set f : ℕ → ℕ := fun m => Nat.findGreatest (fun i => gridTime g i ≤ m * h) b with hf
  have hfb : ∀ m, f m ≤ b := fun m => Nat.findGreatest_le b
  have ht0 : gridTime g 0 = 0 := by
    have := htime 0
    rw [g.time_zero] at this
    exact this
  have hfs : ∀ m : ℕ, gridTime g (f m) ≤ m * h := fun m =>
    Nat.findGreatest_spec (P := fun i => gridTime g i ≤ m * h) (Nat.zero_le b)
      (by rw [ht0]; positivity)
  let F : ℕ → Fin (n + 1) := fun i => ⟨min i n, by omega⟩
  have hF : ∀ i, i ≤ n → ((F i : Fin (n + 1)) : ℕ) = i := fun i hi => min_eq_left hi
  set M := ⌊gridTime g b / h⌋₊ with hM
  set S : Finset (Fin (n + 1)) := insert (F 0) (insert (F a) (insert (F b)
    ((Finset.range (M + 1)).image fun m => F (f m)))) with hS
  have hcard : S.card ≤ M + 4 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have h1 := Finset.card_insert_le (F a) (insert (F b)
      ((Finset.range (M + 1)).image fun m => F (f m)))
    have h2 := Finset.card_insert_le (F b) ((Finset.range (M + 1)).image fun m => F (f m))
    have h3 := Finset.card_image_le (s := Finset.range (M + 1)) (f := fun m => F (f m))
    rw [Finset.card_range] at h3
    omega
  have hSb : ∀ x ∈ S, (x : ℕ) ≤ b := by
    intro x hx
    simp only [hS, Finset.mem_insert, Finset.mem_image] at hx
    rcases hx with rfl | rfl | rfl | ⟨m, -, rfl⟩
    · rw [hF 0 (Nat.zero_le _)]; exact Nat.zero_le _
    · rw [hF a (hab.trans hbn)]; exact hab
    · rw [hF b hbn]
    · rw [hF _ ((hfb m).trans hbn)]; exact hfb m
  have h0S : F 0 ∈ S := Finset.mem_insert_self _ _
  have haS : F a ∈ S := by simp [hS]
  have hbS : F b ∈ S := by simp [hS]
  have hpos : 0 < S.card := Finset.card_pos.2 ⟨_, h0S⟩
  -- every node follows an element of `S`
  have hnear : ∀ i ≤ b, ∃ x ∈ S, (x : ℕ) ≤ i ∧ gridTime g i - gridTime g x ≤ 2 * h := by
    intro i hi
    set m := ⌊gridTime g i / h⌋₊ with hm
    have hi0 : 0 ≤ gridTime g i := stb_time_nonneg g i
    have hm1 : (m : ℝ) * h ≤ gridTime g i :=
      (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg hi0 hh.le))
    have hm2 : gridTime g i < (m + 1) * h := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
    have hmM : m ≤ M := Nat.floor_le_floor (div_le_div_of_nonneg_right (hmono hi) hh.le)
    have hle : f m ≤ i := by
      by_contra hlt
      have hlt := not_le.1 hlt
      have h1 := (hfs m).trans hm1
      have h2 : gridTime g i < gridTime g (f m) := by
        have h3 := g.strictMono (show F i < F (f m) by
          rw [Fin.lt_def, hF i (hi.trans hbn), hF _ ((hfb m).trans hbn)]; exact hlt)
        rwa [← htime, ← htime, hF i (hi.trans hbn), hF _ ((hfb m).trans hbn)] at h3
      linarith
    refine ⟨F (f m), ?_, ?_, ?_⟩
    · simp only [hS, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
      exact Or.inr (Or.inr (Or.inr ⟨m, by omega, rfl⟩))
    · rw [hF _ ((hfb m).trans hbn)]; exact hle
    · rw [hF _ ((hfb m).trans hbn)]
      rcases hle.eq_or_lt with h1 | h1
      · rw [h1, sub_self]; positivity
      · have h2 : ¬ gridTime g (f m + 1) ≤ m * h :=
          Nat.findGreatest_is_greatest (P := fun i => gridTime g i ≤ m * h) (Nat.lt_succ_self _)
            (by omega)
        have h3 := stb_step_le_mesh g (f m)
        have h4 := not_le.1 h2
        linarith
  obtain ⟨nc, hnc⟩ : ∃ nc, S.card = nc + 1 := ⟨S.card - 1, by omega⟩
  set e := S.orderEmbOfFin hnc with he
  have heS : ∀ t, e t ∈ S := fun t => Finset.orderEmbOfFin_mem S hnc t
  have hsurj : ∀ x ∈ S, ∃ t, e t = x := fun x hx => by
    have : x ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hx
    exact this
  have he0 : e 0 = 0 := by
    obtain ⟨t, ht⟩ := hsurj _ h0S
    have h1 : e 0 ≤ e t := e.monotone (Fin.zero_le t)
    have h2 : ((e t : Fin (n + 1)) : ℕ) = 0 := by rw [ht]; exact hF 0 (Nat.zero_le _)
    have h3 := Fin.le_def.1 h1
    rw [h2] at h3
    exact Fin.ext (Nat.le_zero.1 h3)
  have hel : ((e (Fin.last nc) : Fin (n + 1)) : ℕ) = b := by
    obtain ⟨t, ht⟩ := hsurj _ hbS
    have h1 : e t ≤ e (Fin.last nc) := e.monotone (Fin.le_last t)
    have h2 : ((e t : Fin (n + 1)) : ℕ) = b := by rw [ht]; exact hF b hbn
    have h3 := Fin.le_def.1 h1
    rw [h2] at h3
    exact le_antisymm (hSb _ (heS _)) h3
  obtain ⟨k₀, hk₀⟩ := hsurj _ haS
  have hk₀' : ((e k₀ : Fin (n + 1)) : ℕ) = a := by rw [hk₀]; exact hF a (hab.trans hbn)
  let gc : GridNodes nc := ⟨fun k => g.time (e k), by rw [he0]; exact g.time_zero,
    g.strictMono.comp e.strictMono⟩
  refine ⟨nc, gc, e, k₀, ⟨e.strictMono, fun _ => rfl⟩, hk₀', hel, ?_, ?_, ?_⟩
  · refine Real.iSup_le (fun k => ?_) (by positivity)
    change g.time (e k.succ) - g.time (e k.castSucc) ≤ 3 * h
    have hlt : e k.castSucc < e k.succ := e.strictMono Fin.castSucc_lt_succ
    have hlt' := Fin.lt_def.1 hlt
    obtain ⟨x, hx, hxi, hxs⟩ := hnear ((e k.succ : Fin (n + 1)) - 1 : ℕ)
      (by have := hSb _ (heS k.succ); omega)
    obtain ⟨t, rfl⟩ := hsurj x hx
    have ht : t ≤ k.castSucc := by
      have h1 : e t < e k.succ := Fin.lt_def.2 (by omega)
      exact Fin.le_castSucc_iff.2 (e.lt_iff_lt.1 h1)
    have h1 := stb_step_le_mesh g ((e k.succ : Fin (n + 1)) - 1 : ℕ)
    rw [Nat.sub_add_cancel (by omega)] at h1
    have h2 := hmono (Fin.le_def.1 (e.monotone ht))
    rw [← htime, ← htime]
    linarith
  · have h1 : (nc : ℝ) ≤ M + 3 := by
      have : nc ≤ M + 3 := by omega
      exact_mod_cast this
    have h2 : (M : ℝ) ≤ gridTime g b / h :=
      Nat.floor_le (div_nonneg (stb_time_nonneg g b) hh.le)
    linarith
  · intro i hai hib
    obtain ⟨x, hx, hxi, hxs⟩ := hnear i hib
    obtain ⟨t, rfl⟩ := hsurj x hx
    rcases le_total k₀ t with h1 | h1
    · exact ⟨t, h1, hxi, hxs⟩
    · refine ⟨k₀, le_rfl, by omega, ?_⟩
      have := hmono (Fin.le_def.1 (e.monotone h1))
      linarith

end Coarse

/-! ### The node conditions of the trace estimate and their measurability -/

/-- The conditions at a point `p = (Z, s)` under which the trace estimate (8.13) for (14.14)
[wa:trace] applies along the root field of the base matrix `H₀`: a gapped root, the field cap `V`
and the gate conditions for the frozen exponent `φ`, scale `r` and masses `w` (§14.6). -/
structure ConjActiveProb_Node (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (φ r w : Site l → ℝ)
    (κ σ V₀ ε V : ℝ) (p : (Site l → ℝ) × ℝ) : Prop where
  dom : p ∈ rootDomain' H0 E γ
  cap : FieldCap (stateData' H0 E γ p) V
  gate : ConjActiveDil_Gate (stateData' H0 E γ p) φ r w κ σ V₀ ε

section Meas

variable {α : Type*} {mα : MeasurableSpace α}

private theorem cp_matBorel {m n β : Type*} [Countable m] [Countable n] [TopologicalSpace β]
    [MeasurableSpace β] [SecondCountableTopology β] [BorelSpace β] :
    BorelSpace (Matrix m n β) :=
  inferInstanceAs (BorelSpace (m → n → β))

private theorem cp_matCount {m n : Type*} [Countable m] [Countable n] :
    SecondCountableTopology (Matrix m n ℂ) :=
  inferInstanceAs (SecondCountableTopology (m → n → ℂ))

attribute [local instance] cp_matBorel cp_matCount

private theorem cp_msub {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun x => A x - B x :=
  (continuous_fst.sub continuous_snd).measurable.comp (hA.prodMk hB)

private theorem cp_madd {A B : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun x => A x + B x :=
  (continuous_fst.add continuous_snd).measurable.comp (hA.prodMk hB)

private theorem cp_mdiag {v : α → Site l → ℂ} (hv : Measurable v) :
    Measurable fun x => (diagonal (v x) : Matrix (Site l) (Site l) ℂ) :=
  (continuous_id.matrix_diagonal).measurable.comp hv

private theorem cp_mulVec {A : α → Matrix (Site l) (Site l) ℂ} {v : α → Site l → ℂ}
    (hA : Measurable A) (hv : Measurable v) : Measurable fun x => A x *ᵥ v x :=
  (continuous_fst.matrix_mulVec continuous_snd).measurable.comp (hA.prodMk hv)

private theorem cp_minv {A : α → Matrix (Site l) (Site l) ℂ} (hA : Measurable A) :
    Measurable fun x => (A x)⁻¹ := by
  have e : (fun x => (A x)⁻¹) = fun x => ((A x).det)⁻¹ • (A x).adjugate := by
    funext x
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  have h1 : Measurable fun x => ((A x).det)⁻¹ :=
    (continuous_id.matrix_det.measurable.comp hA).inv
  have h2 : Measurable fun x => (A x).adjugate :=
    (continuous_id.matrix_adjugate.measurable.comp hA)
  exact (continuous_fst.smul continuous_snd).measurable.comp (h1.prodMk h2)

private theorem cp_opNorm_meas {M : α → Matrix (Site l) (Site l) ℂ} (hM : Measurable M) (t : ℝ) :
    MeasurableSet {ω | OpNormLe (M ω) t} := by
  have hc : IsClosed {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} := by
    have e : {N : Matrix (Site l) (Site l) ℂ | OpNormLe N t} = ⋂ x : Site l → ℂ,
        {N | ∑ a, ‖(N *ᵥ x) a‖ ^ 2 ≤ t ^ 2 * ∑ a, ‖x a‖ ^ 2} := by
      ext N
      simp [OpNormLe]
    rw [e]
    refine isClosed_iInter fun x => isClosed_le ?_ continuous_const
    have : Continuous fun N : Matrix (Site l) (Site l) ℂ => N *ᵥ x :=
      Continuous.matrix_mulVec continuous_id continuous_const
    fun_prop
  exact hM hc.measurableSet

/-- A family of closed conditions, continuous in the vector, reduces to a countable one. -/
private theorem cp_forall_meas {f : α → (Site l → ℂ) → ℝ} (hf : ∀ v, Measurable fun x => f x v)
    (hc : ∀ x, Continuous (f x)) : MeasurableSet {x | ∀ v, f x v ≤ 0} := by
  have e : {x | ∀ v, f x v ≤ 0} =
      ⋂ i : ℕ, {x | f x (TopologicalSpace.denseSeq (Site l → ℂ) i) ≤ 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    refine ⟨fun h i => h _, fun h v => ?_⟩
    have hcl : IsClosed {v | f x v ≤ 0} := isClosed_le (hc x) continuous_const
    have hd := (TopologicalSpace.denseRange_denseSeq (Site l → ℂ)).closure_range
    have hs : closure (Set.range (TopologicalSpace.denseSeq (Site l → ℂ))) ⊆ {v | f x v ≤ 0} :=
      hcl.closure_subset_iff.2 (by rintro _ ⟨i, rfl⟩; exact h i)
    exact hs (hd ▸ Set.mem_univ v)
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_le (hf _) measurable_const

private theorem cp_four_meas {W : α → Site l → ℝ} {T : α → Matrix (Site l) (Site l) ℂ}
    (hW : ∀ x, Measurable fun a => W a x) (hT : Measurable T) (σ : ℝ) :
    MeasurableSet {a | ConjActiveDil_Four (W a) σ (T a)} := by
  have hTe : ∀ x y, Measurable fun a => T a x y := fun x y => stp_meas_matrix.1 hT x y
  have m1 : MeasurableSet {a | ∀ x, ∑ z, ‖T a z x‖ ^ 2 ≤ 2 * W a x} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le
      (Finset.measurable_sum _ fun z _ => (hTe z x).norm.pow_const 2) ((hW x).const_mul 2)
  have m3 : MeasurableSet {a | ∀ x, ∑ z, ‖T a z x‖ ^ 4 / W a z ≤ σ ^ 4 * W a x ^ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => measurableSet_le
      (Finset.measurable_sum _ fun z _ => ((hTe z x).norm.pow_const 4).div (hW z))
      (((hW x).pow_const 2).const_mul _)
  have m2 : MeasurableSet {a | ∀ v : Site l → ℂ, (∑ z, ‖(T a *ᵥ v) z‖ ^ 4 / W a z) -
      σ ^ 4 * (∑ x, ‖v x‖ ^ 2) ^ 2 ≤ 0} := by
    refine cp_forall_meas (fun v => ?_) fun a => ?_
    · refine (Finset.measurable_sum _ fun z _ => ?_).sub measurable_const
      exact (((measurable_pi_apply z).comp (cp_mulVec hT measurable_const)).norm.pow_const 4).div
        (hW z)
    · have : Continuous fun v : Site l → ℂ => T a *ᵥ v :=
        Continuous.matrix_mulVec continuous_const continuous_id
      fun_prop
  have e : {a | ConjActiveDil_Four (W a) σ (T a)} = {a | ∀ x, ∑ z, ‖T a z x‖ ^ 2 ≤ 2 * W a x} ∩
      ({a | ∀ v : Site l → ℂ, (∑ z, ‖(T a *ᵥ v) z‖ ^ 4 / W a z) -
      σ ^ 4 * (∑ x, ‖v x‖ ^ 2) ^ 2 ≤ 0} ∩
      {a | ∀ x, ∑ z, ‖T a z x‖ ^ 4 / W a z ≤ σ ^ 4 * W a x ^ 2}) := by
    ext a
    simp only [ConjActiveDil_Four, Set.mem_ofPred_eq, Set.mem_inter_iff, sub_nonpos]
  rw [e]
  exact m1.inter (m2.inter m3)

/-- The gate conditions are Borel in the resolvent and the field. -/
private theorem cp_gate_meas (mm β : ℝ) {G : α → Matrix (Site l) (Site l) ℂ}
    {ν : α → Site l → ℂ} (hG : Measurable G) (hν : Measurable ν) (φ r w : Site l → ℝ)
    (κ σ V₀ ε : ℝ) :
    MeasurableSet {a | ConjActiveDil_Gate ⟨mm, β, G a, ν a⟩ φ r w κ σ V₀ ε} := by
  let d : α → RespData l := fun a => ⟨mm, β, G a, ν a⟩
  have hGe : ∀ a b, Measurable fun q => (d q).G a b := fun a b => stp_meas_matrix.1 hG a b
  have hy : ∀ a, Measurable fun q => (d q).y a := fun a =>
    Complex.measurable_im.comp ((measurable_pi_apply a).comp hν)
  have hmass : ∀ a, Measurable fun q => (d q).mass a := fun a => by
    simp only [RespData.mass, RespData.h, d]
    exact ((hy a).pow_const 2).const_mul _
  have hC : Measurable fun q => (d q).C := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [RespData.C, of_apply, d]
    exact ((((Complex.measurable_ofReal.comp (hy a).sqrt)).const_mul _).mul
      (hGe a b)).mul (Complex.measurable_ofReal.comp (hy b).sqrt)
  have hCe : ∀ a b, Measurable fun q => (d q).C a b := fun a b => stp_meas_matrix.1 hC a b
  have hD : ∀ a b, Measurable fun q => (d q).D a b := fun a b => by
    simp only [RespData.D]
    exact ((hCe a b).norm.pow_const 2).div (((hmass a).const_mul _).mul (hmass b))
  have hQd : Measurable fun q => (d q).Qd := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [RespData.Qd, of_apply, d]
    exact (((hGe a b).pow_const 2).const_mul _).mul
      (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
  have hS : Measurable fun q => (d q).S := by
    simp only [RespData.S]
    exact cp_minv (cp_msub measurable_const hQd)
  have hZ : ∀ j, Measurable fun q => (d q).Zdir j := fun j => by
    refine measurable_pi_iff.2 fun a => ?_
    simp only [RespData.Zdir]
    by_cases haj : a = j
    · simp only [haj, ↓reduceIte]
      exact Complex.measurable_ofReal.comp
        ((((hmass j).const_mul _).sqrt).const_div _)
    · simp only [haj, ↓reduceIte]
      exact measurable_const
  have hu : ∀ j, Measurable fun q => (d q).u j := fun j => by
    simp only [RespData.u]
    exact (cp_mulVec (stp_mmul hS hQd) (hZ j)).neg
  have hB : Measurable fun q => (d q).B := by
    simp only [RespData.B]
    refine Finset.measurable_sum _ fun j _ => ?_
    exact cp_msub (cp_msub (stp_mmul (stp_mmul (cp_mdiag (hu j)) hC) (cp_mdiag (hu j)))
      (stp_mmul (stp_mmul (cp_mdiag (hZ j)) hC) (cp_mdiag (hu j))))
      (stp_mmul (stp_mmul (cp_mdiag (hu j)) hC) (cp_mdiag (hZ j)))
  have hgd : Measurable fun q => (d q).gd := by
    refine measurable_pi_iff.2 fun a => ?_
    simp only [RespData.gd]
    exact (stp_meas_matrix.1 (stp_mmul (stp_mmul hC hB) hC) a a).div
      (Complex.measurable_ofReal.comp ((hmass a).const_mul _))
  have hVc : Measurable fun q => (d q).Vc := by
    simp only [RespData.Vc, RespData.v]
    exact cp_madd (cp_mdiag (cp_mulVec hS hgd)) hB
  have hJ : Measurable fun q => (d q).J 0 := by
    simp only [RespData.J]
    refine Measurable.iSup fun a => Finset.measurable_sum _ fun b _ => ?_
    simp only [mul_zero, pow_zero, mul_one]
    exact (hmass b).mul ((hD a b).pow_const 2)
  have hAQ : Measurable fun q => analyticQ (d q).G (d q).β := by
    refine stp_meas_matrix.2 fun a b => ?_
    simp only [analyticQ, of_apply, d]
    exact ((hGe a b).pow_const 2).const_mul _
  have hT : ∀ ψ : Site l → ℝ, Measurable fun q => conjActiveCol_T (d q) ψ := fun ψ => by
    simp only [conjActiveCol_T]
    exact stp_mmul (stp_mmul measurable_const hC) measurable_const
  have hKc : ∀ x, Measurable fun q => (d q).m * (d q).mass x := fun x => (hmass x).const_mul _
  have m1 : MeasurableSet {q | ∀ x, κ⁻¹ * r x ^ 2 ≤ (d q).β * (d q).y x ∧
      (d q).β * (d q).y x ≤ κ * r x ^ 2} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => (measurableSet_le measurable_const
      ((hy x).const_mul β)).inter (measurableSet_le ((hy x).const_mul β) measurable_const)
  have m2 : MeasurableSet {q | ∀ x, κ⁻¹ * w x ≤ (d q).m * (d q).mass x ∧
      (d q).m * (d q).mass x ≤ κ * w x} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun x => (measurableSet_le measurable_const
      (hKc x)).inter (measurableSet_le (hKc x) measurable_const)
  have m3 := cp_four_meas hKc (hT φ) σ
  have m4 := cp_four_meas hKc (hT fun x => -φ x) σ
  have m5 := cp_opNorm_meas hAQ (1 / 4)
  have m6 := cp_opNorm_meas hVc V₀
  have m7 : MeasurableSet {q | (d q).J 0 ≤ ε * (d q).m} :=
    measurableSet_le hJ (measurable_const : Measurable fun _ => ε * mm)
  convert m1.inter (m2.inter (m3.inter (m4.inter (m5.inter (m6.inter m7))))) using 1
  exact Set.ext fun a => ⟨fun h => ⟨h.scale, h.mass, h.pos, h.neg, h.gap, h.drift, h.energy⟩,
    fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩⟩

private theorem cp_field_meas {E γ : ℝ} (hγ : 0 < γ) (s : ℝ) :
    (Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      rootField' q.1.val E γ (q.2, s)) ∧
    Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      stateG' q.1.val E γ (q.2, s) := by
  obtain ⟨-, h2, h3⟩ := rootField_smooth' (l := l) E γ hγ
  have hι : Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) =>
      (q.1, (q.2, s)) := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  have h2' := h2.comp hι
  have h3' := h3.comp hι
  simp only [Function.comp_def] at h2' h3'
  exact ⟨h2', h3'⟩

/-- The node conditions are Borel jointly in the base matrix and the potential. -/
theorem conjActiveProb_node_meas {E γ : ℝ} (hγ : 0 < γ) (φ r w : Site l → ℝ)
    (κ σ V₀ ε V s : ℝ) :
    MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      ConjActiveProb_Node q.1.val E γ φ r w κ σ V₀ ε V (q.2, s)} := by
  obtain ⟨hν, hG⟩ := cp_field_meas (l := l) (E := E) hγ s
  have hνe : ∀ x, Measurable fun q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} ×
      (Site l → ℝ) => rootField' q.1.val E γ (q.2, s) x := fun x => (measurable_pi_apply x).comp hν
  have m1 : MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      (q.2, s) ∈ rootDomain' q.1.val E γ} := by
    have e : {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
        (q.2, s) ∈ rootDomain' q.1.val E γ} = {q | 0 < (rootField' q.1.val E γ (q.2, s) 0).im} := by
      ext q
      simp only [Set.mem_ofPred_eq]
      constructor
      · intro h
        obtain ⟨_, hq⟩ := conjActiveDil_root q.1.property hγ h
        exact hq.1.2.2 0
      · intro h
        by_contra hn
        rw [rootField', dite_eq_right hn] at h
        simp at h
    rw [e]
    exact measurableSet_lt measurable_const (Complex.measurable_im.comp (hνe 0))
  have m2 : MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      FieldCap (stateData' q.1.val E γ (q.2, s)) V} := by
    simp only [FieldCap]
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_le
      ((hνe a).norm.add ((Complex.measurable_im.comp (hνe a)).const_div 1)) measurable_const
  have m3 := cp_gate_meas (1 / γ) (remVar γ s) hG hν φ r w κ σ V₀ ε
  convert m1.inter (m2.inter m3) using 1
  exact Set.ext fun q => ⟨fun h => ⟨h.dom, h.cap, h.gate⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

/-- A bound of the conjugated resolvent is Borel jointly in the base matrix and the potential. -/
theorem conjActiveProb_M_meas {E γ : ℝ} (hγ : 0 < γ) (φ r : Site l → ℝ) (s t : ℝ) :
    MeasurableSet {q : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ) |
      OpNormLe (conjActiveDil_M (stateData' q.1.val E γ (q.2, s)) φ r) t} := by
  obtain ⟨-, hG⟩ := cp_field_meas (l := l) (E := E) hγ s
  refine cp_opNorm_meas ?_ t
  simp only [conjActiveDil_M]
  exact stp_mmul (stp_mmul measurable_const hG) measurable_const

end Meas

/-! ### The oscillation of the native path between two coarse nodes -/

section Osc

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- One step of the native path at every index. -/
private theorem cp_gridX_succ (g : GridNodes n) (γ : ℝ) (k : ℕ) (ω : GridSpace (Site l) n Ωs)
    (y : Site l) : gridX g γ (k + 1) ω y =
      gridX g γ k ω y + Real.sqrt (g.stepVarN γ k) * drawAt ω k y := by
  by_cases hk : k < n
  · have h := congrFun (gridX_succ_sub g γ k hk ω) y
    simp only [Pi.sub_apply] at h
    linarith
  · have e : gridX g γ (k + 1) ω y = gridX g γ k ω y := by
      unfold gridX
      refine Finset.sum_congr rfl fun j _ => ?_
      have := j.isLt
      rw [ite_eq_left (show (j : ℕ) < k + 1 by omega), ite_eq_left (show (j : ℕ) < k by omega)]
    rw [e]
    simp [drawAt, hk]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The increment of the native path as a sum over the steps. -/
private theorem cp_gridX_sum (g : GridNodes n) (γ : ℝ) (a : ℕ) (ω : GridSpace (Site l) n Ωs)
    (y : Site l) (i : ℕ) (hai : a ≤ i) : gridX g γ i ω y - gridX g γ a ω y =
      ∑ j ∈ Finset.range i, if a ≤ j then Real.sqrt (g.stepVarN γ j) * drawAt ω j y else 0 := by
  induction i, hai using Nat.le_induction with
  | base =>
    rw [sub_self, Finset.sum_eq_zero]
    intro j hj
    exact ite_eq_right (not_le.2 (Finset.mem_range.1 hj))
  | succ i hi ih =>
    rw [Finset.sum_range_succ, ← ih, ite_eq_left hi, cp_gridX_succ]
    ring

/-- Over a time interval of length `H` after a node `a`, one coordinate of the native path moves by
`ρ` with probability at most `2e^{−ρ²/(2γH)}`, for any number of steps. -/
private theorem cp_osc_one (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
    (g : GridNodes n) {γ H ρ : ℝ} (hγ : 0 < γ) (hH : 0 < H) (hρ : 0 ≤ ρ) (a : ℕ) (y : Site l) :
    gridMeasure P {ω : GridSpace (Site l) n Ωs | ∃ i ≤ n, a ≤ i ∧ gridTime g i - gridTime g a ≤ H ∧
        ρ ≤ |gridX g γ i ω y - gridX g γ a ω y|} ≤
      ENNReal.ofReal (2 * Real.exp (-ρ ^ 2 / (2 * (γ * H)))) := by
  classical
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  let b : ℕ → Site l → GridSpace (Site l) n Ωs → EuclideanSpace ℝ (Fin 1) := fun j c _ =>
    if (a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H) ∧ c = y then e0 else 0
  have hσ : 0 < Real.sqrt (γ * H) := Real.sqrt_pos.2 (mul_pos hγ hH)
  have hσ2 : Real.sqrt (γ * H) ^ 2 = γ * H := Real.sq_sqrt (mul_pos hγ hH).le
  have hbn : ∀ j ω, ∑ c, ‖b j c ω‖ ^ 2 =
      if a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H then 1 else 0 := by
    intro j ω
    rw [Finset.sum_eq_single y (fun c _ hc => by simp [b, hc]) (by simp)]
    by_cases h : a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H
    · simp only [b, h, and_self, ↓reduceIte, he0]
      norm_num
    · simp only [b, h, false_and, ↓reduceIte, norm_zero]
      norm_num
  let f : ℕ → ℝ := fun j => max 0 (min (gridTime g j - gridTime g a) H)
  have hcap : ∀ ω, ∑ j ∈ Finset.range n, g.stepVarN γ j * ∑ c, ‖b j c ω‖ ^ 2 ≤
      Real.sqrt (γ * H) ^ 2 := by
    intro ω
    rw [hσ2]
    have h1 : ∀ j ∈ Finset.range n, g.stepVarN γ j * ∑ c, ‖b j c ω‖ ^ 2 ≤
        γ * (f (j + 1) - f j) := by
      intro j _
      rw [hbn j ω]
      have hm := stb_time_mono g (Nat.le_succ j)
      split_ifs with h
      · have h2 := (stb_stepVar g hγ.le j).2
        have h3 : remVar γ (gridTime g j) ≤ γ := by
          have := Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g j))
          rw [remVar]
          nlinarith
        have h4 := stb_time_mono g h.1
        have e1 : f (j + 1) = gridTime g (j + 1) - gridTime g a := by
          simp only [f]
          rw [min_eq_left h.2, max_eq_right (by linarith)]
        have e2 : f j = gridTime g j - gridTime g a := by
          simp only [f]
          rw [min_eq_left (by linarith [h.2]), max_eq_right (by linarith)]
        rw [mul_one, e1, e2]
        refine h2.trans ?_
        have := mul_le_mul_of_nonneg_right h3
          (show 0 ≤ gridTime g (j + 1) - gridTime g j by linarith)
        linarith
      · rw [mul_zero]
        refine mul_nonneg hγ.le (sub_nonneg.2 ?_)
        exact max_le_max le_rfl (min_le_min (by linarith) le_rfl)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.mul_sum, Finset.sum_range_sub]
    refine mul_le_mul_of_nonneg_left ?_ hγ.le
    have h2 : f n ≤ H := max_le hH.le (min_le_right _ _)
    have h3 : 0 ≤ f 0 := le_max_left _ _
    linarith
  have h := grid_cosh_maximal (ι := Site l) P g hγ b (fun j c => measurable_const)
    (fun _ _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl) (fun _ _ _ => rfl)
    hσ hρ hcap
  rw [hσ2] at h
  refine (measure_mono ?_).trans h
  rintro ω ⟨i, hin, hai, hiH, hρi⟩
  refine ⟨i, hin, hρi.trans (le_of_eq ?_)⟩
  have e : ∑ j ∈ Finset.range i, ((1 : ℝ) * Real.sqrt (g.stepVarN γ j)) •
      ∑ c, drawAt ω j c • b j c ω = (gridX g γ i ω y - gridX g γ a ω y) • e0 := by
    rw [cp_gridX_sum g γ a ω y i hai, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj1 : gridTime g (j + 1) ≤ gridTime g i := stb_time_mono g (Finset.mem_range.1 hj)
    rw [Finset.sum_eq_single y (fun c _ hc => by simp [b, hc]) (by simp), one_mul, smul_smul]
    by_cases haj : a ≤ j
    · have h1 : a ≤ j ∧ gridTime g (j + 1) - gridTime g a ≤ H := ⟨haj, by linarith⟩
      simp only [b, h1, and_self, ↓reduceIte]
    · simp [b, haj]
  rw [e, norm_smul, he0, mul_one, Real.norm_eq_abs]

end Osc

/-! ### The trace estimate on a grid with polynomially many nodes -/

section OnGrid

private theorem cp_grid (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∃ AF : ℝ, 0 ≤ AF ∧ ∃ C : ℝ, 0 < C ∧
    ∀ χ L1 Cdim D : ℝ, 0 < χ → 0 < L1 → 0 < D →
    ∃ M0 : ℝ, ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (Ng : ℝ) (k₀ : ℕ) (z : Site l → ℝ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (φ r w : Site l → ℝ) (σ V₀ ε : ℝ),
      M0 ≤ M → 1 ≤ M → M ≤ Ng → M ^ χ ≤ Ng → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim →
      (l : ℝ) ^ 2 ≤ Ng → g.MeshCond Ng (2 * AF + 10) →
      1 ≤ truncCap (Fintype.card (Site l)) n Ng (max (AF + 4) D) →
      truncCap (Fintype.card (Site l)) n Ng (max (AF + 4) D) ^ 2 ≤ Ng →
      gridTime g n - gridTime g k₀ ≤ 2 → (remVar γ (gridTime g n))⁻¹ ≤ Ng →
      RealSym H0 → (∀ y, 0 < r y ∧ Ng⁻¹ ≤ r y ^ 2) → (∀ y, 0 < w y ∧ Ng⁻¹ ≤ w y) →
      0 ≤ σ → σ ≤ M ^ (-χ) → 0 ≤ V₀ →
      κ * (V₀ + C * Real.sqrt ε) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) →
      4 * L1 * Real.exp (2 * Hs) ≤ Ng → k₀ ≤ n → 0 < n →
      let Mf : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p =>
        conjActiveDil_M (stateData' H0 E γ p) φ r
      let X : GridSpace (Site l) n Ωs → ℕ → Site l → ℝ := fun ω t =>
        z + fun y => gridX g γ (k₀ + t) ω y - gridX g γ k₀ ω y
      OpNormLe (Mf (z, gridTime g k₀)) L1 →
      gridMeasure P {ω | ∃ t, k₀ + t ≤ n ∧
        (∀ t' < t, ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (X ω t', gridTime g (k₀ + t'))) ∧
        ¬ OpNormLe (Mf (X ω t, gridTime g (k₀ + t)))
          (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t) - gridTime g k₀)))} ≤
        ENNReal.ofReal (2 * M ^ (-D)) := by
  classical
  obtain ⟨Hs, hHs, AF, hAF, C, hC, hbar⟩ := conjActiveDil_barrier κ hκ
  refine ⟨Hs, hHs, AF, hAF, C, hC, fun χ L1 Cdim D hχ hL1 hD => ?_⟩
  obtain ⟨M0, hM0⟩ := hbar χ L1 Cdim D hχ hL1 hD
  refine ⟨M0, ?_⟩
  intro M l _ γ n Ωs _ P _ g Ng k₀ z H0 E φ r w σ V₀ ε hM hM1 hMN hMχ hγ hγ1 hdim hlN hmesh hx1 hx2
    ht2 hrv hH hr hw hσ hσM hV₀ hκ' hLN hk₀ hn Mf X hstart
  set x := truncCap (Fintype.card (Site l)) n Ng (max (AF + 4) D) with hx
  have hNg1 : 1 ≤ Ng := hM1.trans hMN
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  -- the bound at the start, and the size of the bound
  have hB : ∀ i, k₀ ≤ i → i ≤ n → L1 ≤ 4 * L1 * Real.exp (Hs * (gridTime g i - gridTime g k₀)) ∧
      4 * L1 * Real.exp (Hs * (gridTime g i - gridTime g k₀)) ≤ Ng := by
    intro i hi hin
    have h1 : 0 ≤ gridTime g i - gridTime g k₀ := sub_nonneg.2 (hmono hi)
    have h2 : gridTime g i - gridTime g k₀ ≤ 2 := by linarith [hmono hin]
    have h3 : 1 ≤ Real.exp (Hs * (gridTime g i - gridTime g k₀)) :=
      Real.one_le_exp (mul_nonneg hHs.le h1)
    constructor
    · nlinarith
    · refine le_trans ?_ hLN
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      nlinarith
  by_cases hz : ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (z, gridTime g k₀)
  swap
  · have : {ω : GridSpace (Site l) n Ωs | ∃ t, k₀ + t ≤ n ∧
        (∀ t' < t, ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (X ω t', gridTime g (k₀ + t'))) ∧
        ¬ OpNormLe (Mf (X ω t, gridTime g (k₀ + t)))
          (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t) - gridTime g k₀)))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro ω ⟨t, htn, hnode, hbad⟩
      have hX0 : X ω 0 = z := by
        funext y
        simp [X]
      rcases Nat.eq_zero_or_pos t with rfl | ht
      · rw [hX0, Nat.add_zero] at hbad
        exact hbad (cp_op_mono (hB k₀ le_rfl hk₀).1 hL1.le hstart)
      · have := hnode 0 ht
        rw [hX0, Nat.add_zero] at this
        exact hz this
    rw [this, measure_empty]
    exact zero_le
  set guard := conjActiveDil_guard H0 E γ φ r Ng g with hguard
  set z₀ : GridSpace (Site l) n Ωs → Site l → ℝ := fun _ => z with hz₀
  have hgm : ∀ k, MeasurableSet (guard k) := fun k =>
    conjActiveDil_guard_meas hH hγ E φ r Ng g k
  have hz₀m : Measurable[gridPast k₀] z₀ := measurable_const
  -- the stop
  let OK : GridSpace (Site l) n Ωs → ℕ → Prop := fun ω i => k₀ ≤ i →
    frozenActive g γ guard x k₀ z₀ (i - k₀) ω ∧
      ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng
        ((frozenSeq g γ guard x k₀ z₀ ω (i - k₀)).2, gridTime g i)
  have hOK : ∀ i, MeasurableSet[gridPast i] {ω | OK ω i} := by
    intro i
    by_cases hi : k₀ ≤ i
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
      obtain ⟨h1, h2⟩ := frozenSeq_adapted (Ωs := Ωs) g γ guard hgm x k₀ z₀ hz₀m m
      have h3 := conjActiveProb_node_meas (l := l) (E := E) hγ φ r w κ σ V₀ ε Ng
        (gridTime g (k₀ + m))
      have h4 : Measurable[gridPast (k₀ + m)] fun ω : GridSpace (Site l) n Ωs =>
          ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
            (frozenSeq g γ guard x k₀ z₀ ω m).2) := measurable_const.prodMk h1
      have e : {ω | OK ω (k₀ + m)} = {ω | frozenActive g γ guard x k₀ z₀ m ω} ∩
          (fun ω : GridSpace (Site l) n Ωs =>
            ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}),
              (frozenSeq g γ guard x k₀ z₀ ω m).2)) ⁻¹' {q | ConjActiveProb_Node q.1.val E γ φ r w κ
                σ V₀ ε Ng (q.2, gridTime g (k₀ + m))} := by
        ext ω
        simp [OK]
      rw [e]
      exact h2.inter (h4 h3)
    · have e : {ω | OK ω i} = Set.univ := by
        ext ω
        simp [OK, hi]
      rw [e]
      exact @MeasurableSet.univ _ (gridPast i)
  let kk : ℕ → ℕ := fun j => if j = 0 then k₀ else n
  let τ : GridSpace (Site l) n Ωs → ℕ := fun ω => stageStop (OK ω) kk 0
  have hτ := stb_stop_isStopIdx OK kk 0 hOK
  have hτn : ∀ ω, k₀ + τ ω ≤ n := fun ω => by
    have h : τ ω ≤ n - k₀ := stepTestProb_stop_le (OK ω) kk 0
    omega
  have hmain := hM0 M l γ n Ωs P g Ng x k₀ z₀ H0 E φ r w σ V₀ ε τ Set.univ hM hMN hMχ hγ hγ1 hdim
    hlN hmesh hx1 (by
      refine Real.sqrt_le_sqrt ?_
      have := mul_le_mul_of_nonneg_right (le_max_left (AF + 4) D) (Real.log_nonneg hNg1)
      nlinarith) hx2 ht2 hrv hH hr hw hσ hσM hV₀ hκ' hz₀m hτ hτn
          (@MeasurableSet.univ _ (gridPast k₀))
    (fun ω _ => ⟨⟨hz.dom, hz.gate.gap, hz.cap, by
      exact cp_op_mono ((hB k₀ le_rfl hk₀).1.trans (hB k₀ le_rfl hk₀).2) hL1.le hstart⟩, hstart⟩)
    (fun ω _ j hj => by
      have h := stepTestProb_stop_ok (OK ω) kk 0 hj
      have h' := h (Nat.le_add_right k₀ j)
      rw [show kk 0 + j = k₀ + j from rfl, Nat.add_sub_cancel_left] at h'
      exact ⟨h'.1, h'.2.gate⟩)
  rw [measure_univ, mul_one, Set.univ_inter] at hmain
  have htr := truncEvent_compl_le (ι := Site l) P hn hNg1 (D := max (AF + 4) D)
    ((show (0 : ℝ) ≤ AF + 4 by linarith).trans (le_max_left _ _))
  rw [← hx] at htr
  have htr' : ENNReal.ofReal (Ng ^ (-(max (AF + 4) D + 2))) ≤ ENNReal.ofReal (M ^ (-D)) := by
    refine ENNReal.ofReal_le_ofReal ?_
    refine (Real.rpow_le_rpow_of_exponent_le hNg1
      (show -(max (AF + 4) D + 2) ≤ -D by linarith [le_max_right (AF + 4) D])).trans ?_
    exact Real.rpow_le_rpow_of_nonpos (by linarith) hMN (by linarith)
  have hsum : ENNReal.ofReal (2 * M ^ (-D)) = ENNReal.ofReal (M ^ (-D)) +
      ENNReal.ofReal (M ^ (-D)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
    (add_le_add hmain (htr.trans htr')))
  rintro ω ⟨t, htn, hnode, hbad⟩
  by_cases hω : ω ∈ truncEvent x
  swap
  · exact Or.inr hω
  left
  -- the first node where the bound fails
  let p : ℕ → Prop := fun t => ¬ OpNormLe (Mf (X ω t, gridTime g (k₀ + t)))
    (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t) - gridTime g k₀)))
  have hex : ∃ t, p t := ⟨t, hbad⟩
  set t₀ := Nat.find hex with ht₀
  have ht₀t : t₀ ≤ t := Nat.find_min' hex hbad
  have hgood : ∀ t' < t₀, X ω t' ∈ guard (k₀ + t') := fun t' ht' => by
    have h1 := hnode t' (ht'.trans_le ht₀t)
    have h2 : OpNormLe (Mf (X ω t', gridTime g (k₀ + t')))
        (4 * L1 * Real.exp (Hs * (gridTime g (k₀ + t') - gridTime g k₀))) :=
      not_not.1 (Nat.find_min hex ht')
    exact ⟨h1.dom, h1.gate.gap, h1.cap, cp_op_mono (hB _ (Nat.le_add_right _ _) (by omega)).2
      (by positivity) h2⟩
  have hnat : ∀ t' ≤ t₀, (frozenSeq g γ guard x k₀ z₀ ω t').2 = X ω t' := by
    intro t'
    induction t' using Nat.strong_induction_on with
    | _ t' ih =>
      intro ht'
      refine frozenSeq_eq_native g γ guard (zero_le_one.trans hx1) k₀ z₀ ω hω t' fun j hj => ?_
      rw [ih j hj (hj.le.trans ht')]
      exact hgood j (hj.trans_le ht')
  have halive : ∀ t' < t₀, frozenActive g γ guard x k₀ z₀ t' ω := by
    intro t' ht'
    refine ⟨?_, by rw [hnat t' ht'.le]; exact hgood t' ht'⟩
    clear hz hmain
    induction t' with
    | zero => rfl
    | succ m ih =>
      have h1 := ih (by omega)
      have h2 : (frozenSeq g γ guard x k₀ z₀ ω m).2 ∈ guard (k₀ + m) := by
        rw [hnat m (by omega)]; exact hgood m (by omega)
      have h3 : ∀ y, |drawAt ω (k₀ + m) y| ≤ x := fun y => by
        unfold drawAt
        split_ifs
        · exact hω _ y
        · rw [Pi.zero_apply, abs_zero]
          exact zero_le_one.trans hx1
      simp only [frozenSeq]
      rw [ite_eq_left ⟨h1, h2, h3⟩]
  refine ⟨t₀, ?_, ?_⟩
  · by_contra hlt
    have hlt : τ ω < t₀ := not_le.1 hlt
    have h1 : stageStop (OK ω) kk 0 < kk (0 + 1) - kk 0 := by
      change τ ω < n - k₀
      omega
    refine stepTestProb_stop_fail (OK ω) kk 0 h1 fun _ => ?_
    change frozenActive g γ guard x k₀ z₀ (k₀ + τ ω - k₀) ω ∧ ConjActiveProb_Node H0 E γ φ r w κ
      σ V₀ ε Ng ((frozenSeq g γ guard x k₀ z₀ ω (k₀ + τ ω - k₀)).2, gridTime g (k₀ + τ ω))
    rw [Nat.add_sub_cancel_left, hnat _ hlt.le]
    exact ⟨halive _ hlt, hnode _ (hlt.trans_le ht₀t)⟩
  · rw [hnat t₀ le_rfl]
    exact Nat.find_spec hex

end OnGrid

/-! ### The trace estimate on the fine grid -/

section Fine

private theorem cp_num (a c L : ℝ) : ∃ N1 : ℝ, 2 ≤ N1 ∧ ∀ N : ℝ, N1 ≤ N →
    4 * N ^ a * Real.exp (-N) ≤ 1 ∧ c * Real.log N ≤ N ∧ L ≤ N := by
  have h1 := Filter.Tendsto.const_mul (4 : ℝ) (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1
      one_pos)
  rw [mul_zero] at h1
  have h2 : ∀ᶠ N : ℝ in Filter.atTop, 4 * (N ^ a * Real.exp (-1 * N)) < 1 :=
    h1.eventually_lt_const one_pos
  have h3 : ∀ᶠ N : ℝ in Filter.atTop, ‖Real.log N‖ ≤ (|c| + 1)⁻¹ * ‖N‖ :=
    Real.isLittleO_log_id_atTop.def (by positivity)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (h2.and h3)
  refine ⟨max (max N1 2) L, (le_max_right _ _).trans (le_max_left _ _), fun N hN => ?_⟩
  have hN2 : 2 ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  obtain ⟨h4, h5⟩ := hN1 N (((le_max_left _ _).trans (le_max_left _ _)).trans hN)
  refine ⟨by rw [mul_assoc]; simpa only [neg_mul, one_mul] using h4.le, ?_,
    (le_max_right _ _).trans hN⟩
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg hl, Real.norm_of_nonneg (by linarith)] at h5
  have h6 : (|c| + 1) * Real.log N ≤ N := by
    have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ |c| + 1 by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
  nlinarith [le_abs_self c]

/-- The widths of the coarse grid for the scale `N`. -/
private theorem cp_widths {N AF : ℝ} (hN : 3 ≤ N) (hAF : 0 ≤ AF) :
    3 * N ^ (-(2 * AF + 80)) ≤ N ^ (-(2 * AF + 10)) ∧
      2 * N ^ (-(2 * AF + 80)) ≤ N ^ (-37 : ℝ) / 2 ∧
      ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
        N ≤ (N ^ (-37 : ℝ) / 2) ^ 2 / (2 * (γ * (2 * N ^ (-(2 * AF + 80))))) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  set h := N ^ (-(2 * AF + 80)) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hN0 _
  have h70 : ∀ c : ℝ, 1 ≤ c → N ≤ N ^ c := fun c hc => by
    have := Real.rpow_le_rpow_of_exponent_le hN1 hc
    rwa [Real.rpow_one] at this
  refine ⟨?_, ?_, fun γ hγ hγ1 => ?_⟩
  · have h1 : N ^ (-(2 * AF + 10)) = h * N ^ (70 : ℝ) := by
      rw [hh, ← Real.rpow_add hN0]; ring_nf
    rw [h1, mul_comm]
    exact mul_le_mul_of_nonneg_left (hN.trans (h70 70 (by norm_num))) hh0.le
  · have h4 : h ≤ N ^ (-39 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h5 : N ^ (-37 : ℝ) = N ^ (-39 : ℝ) * N ^ 2 := by
      rw [← Real.rpow_natCast N 2, ← Real.rpow_add hN0]; norm_num
    have h8 : 0 < N ^ (-39 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have h9 : 9 ≤ N ^ 2 := by nlinarith
    have h10 := mul_le_mul_of_nonneg_left h9 h8.le
    rw [h5]
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have h2 : (N ^ (-37 : ℝ) / 2) ^ 2 = N ^ (-74 : ℝ) / 4 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
      norm_num
    have h3 : N ^ (-74 : ℝ) = N ^ (-80 : ℝ) * (N ^ 5 * N) := by
      rw [show N ^ 5 * N = N ^ 6 by ring, ← Real.rpow_natCast N 6, ← Real.rpow_add hN0]
      norm_num
    have h4 : h ≤ N ^ (-80 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h6 : (3 : ℝ) ^ 5 ≤ N ^ 5 := pow_le_pow_left₀ (by norm_num) hN 5
    have h7 : 0 < N ^ (-80 : ℝ) := Real.rpow_pos_of_pos hN0 _
    have h8 : γ * h ≤ N ^ (-80 : ℝ) := by nlinarith
    have h9 : N * (2 * (γ * (2 * h))) ≤ N * (4 * N ^ (-80 : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    refine h9.trans ?_
    have h10 : 0 < N ^ (-80 : ℝ) * N := by positivity
    have h11 := mul_le_mul_of_nonneg_left h6 h10.le
    rw [h2, h3]
    linarith

/-- The truncation cap and the union bound of a coarse grid with polynomially many nodes. -/
private theorem cp_counts {N AF D D' c nc : ℝ} (d n : ℕ) (hn : nc = n) (hN : 3 ≤ N) (hD' : 0 ≤ D')
    (hc : c = d) (hc1 : 1 ≤ c) (hcN : c ≤ N) (hnc : 1 ≤ nc)
    (hncN : nc + 1 ≤ N ^ (2 * AF + 83))
    (h1 : 4 * N ^ (2 * AF + 85 + D) * Real.exp (-N) ≤ 1)
    (h2 : (2 * (2 * AF + 85) + 2 * (D' + 2)) * Real.log N ≤ N) :
    1 ≤ truncCap d n N D' ∧ truncCap d n N D' ^ 2 ≤ N ∧
      (nc + 1) * c * (2 * Real.exp (-N)) ≤ N ^ (-D) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg hN1
  have hprod : 1 ≤ nc * c := one_le_mul_of_one_le_of_one_le hnc hc1
  have hP0 : 0 < N ^ (2 * AF + 83) := Real.rpow_pos_of_pos hN0 _
  have h85 : N ^ (2 * AF + 85) = N ^ (2 * AF + 83) * N * N := by
    rw [mul_assoc, show N * N = N ^ 2 by ring, ← Real.rpow_natCast N 2, ← Real.rpow_add hN0]
    norm_num
    ring_nf
  have hlog : 2 * Real.log 2 ≤ 2 * Real.log (2 * nc * c) + 2 * (D' + 2) * Real.log N := by
    have h3 : Real.log 2 ≤ Real.log (2 * nc * c) := Real.log_le_log two_pos (by linarith)
    have h4 : 0 ≤ 2 * (D' + 2) * Real.log N := by positivity
    linarith
  have hl2 := Real.log_two_gt_d9
  refine ⟨?_, ?_, ?_⟩
  · rw [truncCap, ← hn, ← hc]
    exact Real.le_sqrt_of_sq_le (by linarith)
  · rw [truncCap, ← hn, ← hc, Real.sq_sqrt (by linarith)]
    have h3 : Real.log (2 * nc * c) ≤ (2 * AF + 85) * Real.log N := by
      rw [← Real.log_rpow hN0]
      refine Real.log_le_log (by linarith) ?_
      rw [h85]
      have h4 : nc * c ≤ N ^ (2 * AF + 83) * N :=
        mul_le_mul (by linarith) hcN (by linarith) hP0.le
      have h5 : 0 ≤ N ^ (2 * AF + 83) * N := by positivity
      have h6 := mul_le_mul_of_nonneg_left (show 2 ≤ N by linarith) h5
      linarith
    linarith
  · have hND : 0 < N ^ D := Real.rpow_pos_of_pos hN0 _
    rw [Real.rpow_neg hN0.le, ← one_div, le_div_iff₀ hND]
    refine le_trans ?_ h1
    rw [Real.rpow_add hN0, h85]
    have h5 : 0 < Real.exp (-N) := Real.exp_pos _
    have h3 : (nc + 1) * c ≤ N ^ (2 * AF + 83) * N :=
      mul_le_mul hncN hcN (by linarith) hP0.le
    calc (nc + 1) * c * (2 * Real.exp (-N)) * N ^ D
        ≤ N ^ (2 * AF + 83) * N * (2 * Real.exp (-N)) * N ^ D := by gcongr
      _ ≤ N ^ (2 * AF + 83) * N * (4 * N * Real.exp (-N)) * N ^ D := by
          gcongr
          linarith
      _ = _ := by ring

set_option maxHeartbeats 1000000 in
-- the proof has many hypotheses in context
private theorem cp_fine (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∃ C : ℝ, 0 < C ∧
    ∀ χ L1 Cdim D K : ℝ, 0 < χ → χ ≤ 1 → 0 < L1 → 0 < D → 1 ≤ K → Cdim ≤ K →
    ∃ Ag M0 : ℝ, 0 ≤ Ag ∧ 1 ≤ M0 ∧
      ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (a b : ℕ) (z : Site l → ℝ)
      (H0 : Matrix (Site l) (Site l) ℂ) (E : ℝ) (φ r w : Site l → ℝ) (σ V₀ ε : ℝ),
      M0 ≤ M → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim → g.mesh ≤ M ^ (-Ag) →
      a ≤ b → b ≤ n → gridTime g b - gridTime g a ≤ 2 → gridTime g b ≤ M →
      (remVar γ (gridTime g b))⁻¹ ≤ M ^ K →
      RealSym H0 → (∀ y, 0 < r y ∧ (M ^ K)⁻¹ ≤ r y ^ 2) → (∀ y, 0 < w y ∧ (M ^ K)⁻¹ ≤ w y) →
      0 ≤ σ → σ ≤ M ^ (-χ) → 0 ≤ V₀ →
      κ * (V₀ + C * Real.sqrt ε) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) →
      let Mf : (Site l → ℝ) × ℝ → Matrix (Site l) (Site l) ℂ := fun p =>
        conjActiveDil_M (stateData' H0 E γ p) φ r
      let X : GridSpace (Site l) n Ωs → ℕ → Site l → ℝ := fun ω i =>
        z + fun y => gridX g γ i ω y - gridX g γ a ω y
      OpNormLe (Mf (z, gridTime g a)) L1 →
      gridMeasure P {ω | ∃ i, a ≤ i ∧ i ≤ b ∧
        (∀ i', a ≤ i' → i' < i →
          ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε (M ^ K) (X ω i', gridTime g i')) ∧
        ¬ OpNormLe (Mf (X ω i, gridTime g i))
          (5 * L1 * Real.exp (Hs * (gridTime g i - gridTime g a)))} ≤
        ENNReal.ofReal (3 * M ^ (-D)) := by
  classical
  obtain ⟨Hs, hHs, AF, hAF, C, hC, hgrid⟩ := cp_grid κ hκ
  obtain ⟨Vn, hVn1, hnear⟩ := conjActiveProb_near
  refine ⟨Hs, hHs, C, hC, fun χ L1 Cdim D K hχ hχ1 hL1 hD hK hCK => ?_⟩
  obtain ⟨M0, hM0⟩ := hgrid χ L1 Cdim D hχ hL1 hD
  set D' := max (AF + 4) D with hD'
  have hD'0 : 0 ≤ D' := (show (0 : ℝ) ≤ AF + 4 by linarith).trans (le_max_left _ _)
  obtain ⟨N1, hN12, hN1⟩ := cp_num (2 * AF + 85 + D) (2 * (2 * AF + 85) + 2 * (D' + 2))
    (4 * L1 * Real.exp (2 * Hs))
  refine ⟨K * (2 * AF + 80), max (max M0 N1) (max Vn 3), by positivity,
    (by norm_num : (1 : ℝ) ≤ 3).trans ((le_max_right _ _).trans (le_max_right _ _)), ?_⟩
  intro M l _ γ n Ωs _ P _ g a b z H0 E φ r w σ V₀ ε hM hγ hγ1 hdim hmesh hab hbn hs2 hsM hrv hH hr
    hw hσ hσM hV₀ hκ' Mf X hstart
  have hMM0 : M0 ≤ M := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hMN1 : N1 ≤ M := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hMV : Vn ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : 3 ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have hM1 : 1 ≤ M := by linarith
  have hM0' : 0 < M := by linarith
  set Ng := M ^ K with hNg
  have hMNg : M ≤ Ng := by
    have := Real.rpow_le_rpow_of_exponent_le hM1 hK
    rwa [Real.rpow_one] at this
  have hNg1 : 1 ≤ Ng := hM1.trans hMNg
  have hNg3 : 3 ≤ Ng := hM3.trans hMNg
  have hNg0 : 0 < Ng := by linarith
  obtain ⟨hn1, hn2, hn3⟩ := hN1 Ng (hMN1.trans hMNg)
  have hlN : (l : ℝ) ^ 2 ≤ Ng := by
    have h1 : M ^ Cdim ≤ Ng := Real.rpow_le_rpow_of_exponent_le hM1 hCK
    nlinarith [sq_nonneg (l : ℝ)]
  set h : ℝ := Ng ^ (-(2 * AF + 80)) with hh
  have hh0 : 0 < h := Real.rpow_pos_of_pos hNg0 _
  obtain ⟨hw1, hw2, hw3⟩ := cp_widths hNg3 hAF
  rw [← hh] at hw1 hw2
  have hmesh' : g.mesh ≤ h := by
    refine hmesh.trans (le_of_eq ?_)
    rw [hh, hNg, ← Real.rpow_mul hM0'.le]
    congr 1
    ring
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  have hexp1 : ∀ i, a ≤ i → 1 ≤ Real.exp (Hs * (gridTime g i - gridTime g a)) := fun i hi =>
    Real.one_le_exp (mul_nonneg hHs.le (sub_nonneg.2 (hmono hi)))
  have hXa : ∀ ω, X ω a = z := fun ω => by
    funext y
    simp [X]
  rcases hab.eq_or_lt with hab' | hab'
  · -- a window with one node
    have : {ω : GridSpace (Site l) n Ωs | ∃ i, a ≤ i ∧ i ≤ b ∧
        (∀ i', a ≤ i' → i' < i →
          ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (X ω i', gridTime g i')) ∧
        ¬ OpNormLe (Mf (X ω i, gridTime g i))
          (5 * L1 * Real.exp (Hs * (gridTime g i - gridTime g a)))} = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 ?_
      rintro ω ⟨i, h1, h2, -, h3⟩
      obtain rfl : i = a := by omega
      rw [hXa] at h3
      refine h3 (cp_op_mono ?_ hL1.le hstart)
      nlinarith [hexp1 i le_rfl]
    rw [this, measure_empty]
    exact zero_le
  -- the coarse grid
  obtain ⟨nc, gc, e, k₀, hemb, hek₀, hel, hcm, hnc, hcov⟩ :=
    conjActiveProb_coarse g hab hbn hh0 hmesh'
  have htc : ∀ t : Fin (nc + 1), gridTime gc t = gridTime g (e t) := fun t => by
    have h1 := hemb.time_eq t
    simp only [gridTime]
    have e1 : (⟨min (t : ℕ) nc, Nat.lt_succ_of_le (min_le_right _ nc)⟩ : Fin (nc + 1)) = t :=
      Fin.ext (min_eq_left (Nat.lt_succ_iff.1 t.isLt))
    have e2 : (⟨min ((e t : Fin (n + 1)) : ℕ) n, Nat.lt_succ_of_le (min_le_right _ n)⟩ :
        Fin (n + 1)) = e t := Fin.ext (min_eq_left (Nat.lt_succ_iff.1 (e t).isLt))
    rw [e1, e2, h1]
  have hk₀l : k₀ < Fin.last nc := by
    refine lt_of_le_of_ne (Fin.le_last _) fun h => ?_
    rw [h, hel] at hek₀
    omega
  have hncpos : 0 < nc := lt_of_le_of_lt (Nat.zero_le _) (Fin.lt_def.1 hk₀l)
  have hlast : gridTime gc nc = gridTime g b := by
    have := htc (Fin.last nc)
    rwa [hel] at this
  have hk₀t : gridTime gc k₀ = gridTime g a := by rw [htc, hek₀]
  -- the number of coarse nodes
  have hncN : (nc : ℝ) + 1 ≤ Ng ^ (2 * AF + 83) := by
    have h1 : gridTime g b / h ≤ Ng ^ (2 * AF + 81) := by
      rw [div_le_iff₀ hh0, hh, ← Real.rpow_add hNg0]
      rw [show 2 * AF + 81 + -(2 * AF + 80) = 1 by ring, Real.rpow_one]
      exact hsM.trans hMNg
    have h2 : Ng ^ (2 * AF + 83) = Ng ^ (2 * AF + 81) * Ng ^ (2 : ℝ) := by
      rw [← Real.rpow_add hNg0]; ring_nf
    have h3 : (1 : ℝ) ≤ Ng ^ (2 * AF + 81) := Real.one_le_rpow hNg1 (by linarith)
    have h4 : (9 : ℝ) ≤ Ng ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith
    rw [h2]
    have h5 := mul_le_mul_of_nonneg_left h4 (zero_le_one.trans h3)
    linarith
  have hcard : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
    simp [Site, ZMod.card]
    ring
  have hcard1 : (1 : ℝ) ≤ Fintype.card (Site l) := by
    exact_mod_cast Fintype.card_pos (α := Site l)
  have hnc1 : (1 : ℝ) ≤ nc := by exact_mod_cast hncpos
  obtain ⟨hcap1, hcap2, hcount⟩ := cp_counts (c := (l : ℝ) ^ 2) (Fintype.card (Site l)) nc rfl hNg3
    hD'0 hcard.symm (by rwa [hcard] at hcard1) hlN hnc1 hncN hn1 hn2
  -- the coarse process
  let Pc : ∀ _ : Fin (nc + 1), Measure Unit := fun _ => Measure.dirac ()
  let XC : GridSpace (Site l) nc (fun _ => Unit) → ℕ → Site l → ℝ := fun ω t =>
    z + fun y => gridX gc γ (k₀ + t) ω y - gridX gc γ k₀ ω y
  have hcoarse := hM0 M l γ nc (fun _ => Unit) Pc gc Ng k₀ z H0 E φ r w σ V₀ ε hMM0 hM1 hMNg
    ((Real.rpow_le_rpow_of_exponent_le hM1 (hχ1.trans hK))) hγ hγ1 hdim hlN (hcm.trans hw1) hcap1
        hcap2 (by rw [hlast, hk₀t]; exact hs2) (by rw [hlast]; exact hrv) hH hr hw hσ
    hσM hV₀ hκ' hn3 (Nat.lt_succ_iff.1 k₀.isLt) hncpos (by
      change OpNormLe (Mf (z, gridTime gc k₀)) L1
      rw [hk₀t]; exact hstart)
  -- the coarse event as a set of paths
  let ix : ℕ → Fin (nc + 1) := fun j => ⟨min j nc, Nat.lt_succ_of_le (min_le_right _ nc)⟩
  have hix : ∀ j, j ≤ nc → ((ix j : Fin (nc + 1)) : ℕ) = j := fun j hj => min_eq_left hj
  have hixk : ix k₀ = k₀ := Fin.ext (hix _ (Nat.lt_succ_iff.1 k₀.isLt))
  let ZY : (Fin (nc + 1) → Site l → ℝ) → ℕ → Site l → ℝ := fun Y t =>
    z + fun y => Y (ix (k₀ + t)) y - Y k₀ y
  let S : Set (Fin (nc + 1) → Site l → ℝ) := {Y | ∃ t, (k₀ : ℕ) + t ≤ nc ∧
    (∀ t' < t, ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (ZY Y t', gridTime gc (k₀ + t'))) ∧
    ¬ OpNormLe (Mf (ZY Y t, gridTime gc (k₀ + t)))
      (4 * L1 * Real.exp (Hs * (gridTime gc (k₀ + t) - gridTime gc k₀)))}
  have hev : ∀ (s : Fin (nc + 1)) (y : Site l),
      Measurable fun Y : Fin (nc + 1) → Site l → ℝ => Y s y := fun s y =>
    (measurable_pi_apply y).comp (measurable_pi_apply s)
  have hZYm : ∀ t, Measurable fun Y : Fin (nc + 1) → Site l → ℝ =>
      ((⟨H0, hH⟩ : {H : Matrix (Site l) (Site l) ℂ // RealSym H}), ZY Y t) := fun t => by
    refine measurable_const.prodMk (measurable_const.add (measurable_pi_iff.2 fun y => ?_))
    exact (hev _ y).sub (hev _ y)
  have hSm : MeasurableSet S := by
    have e1 : S = ⋃ t : ℕ, ⋃ _ : (k₀ : ℕ) + t ≤ nc, (⋂ t' : ℕ, ⋂ _ : t' < t,
        {Y | ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε Ng (ZY Y t', gridTime gc (k₀ + t'))}) ∩
        {Y | OpNormLe (Mf (ZY Y t, gridTime gc (k₀ + t)))
          (4 * L1 * Real.exp (Hs * (gridTime gc (k₀ + t) - gridTime gc k₀)))}ᶜ := by
      ext Y
      simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_compl_iff, exists_prop]
    rw [e1]
    refine MeasurableSet.iUnion fun t => MeasurableSet.iUnion fun _ =>
      (MeasurableSet.iInter fun t' => MeasurableSet.iInter fun _ => ?_).inter ?_
    · exact hZYm t' (conjActiveProb_node_meas (l := l) (E := E) hγ φ r w κ σ V₀ ε Ng _)
    · exact (hZYm t (conjActiveProb_M_meas (l := l) (E := E) hγ φ r _ _)).compl
  have hXm : ∀ (n' : ℕ) (Ω' : Fin (n' + 1) → Type) [∀ k, MeasurableSpace (Ω' k)] (g' : GridNodes n')
      (j : ℕ), Measurable fun (ω : GridSpace (Site l) n' Ω') (x : Site l) => gridX g' γ j ω x :=
    fun n' Ω' _ g' j => (stp_gridX_measurable g' γ (le_refl j)).mono (gridPast_le j) le_rfl
  have hFm : Measurable fun (ω : GridSpace (Site l) n Ωs) (k : Fin (nc + 1)) x =>
      gridX g γ (e k) ω x := measurable_pi_iff.2 fun k => hXm n Ωs g (e k)
  have hCm : Measurable fun (ω : GridSpace (Site l) nc (fun _ => Unit)) (k : Fin (nc + 1)) x =>
      gridX gc γ k ω x := measurable_pi_iff.2 fun k => hXm nc _ gc k
  have hlaw := gridX_refine (ι := Site l) Pc P gc g e hemb hγ
  have hSf : gridMeasure P {ω : GridSpace (Site l) n Ωs |
      (fun (k : Fin (nc + 1)) x => gridX g γ (e k) ω x) ∈ S} ≤ ENNReal.ofReal (2 * M ^ (-D)) := by
    have h1 : gridMeasure P {ω : GridSpace (Site l) n Ωs |
        (fun (k : Fin (nc + 1)) x => gridX g γ (e k) ω x) ∈ S} =
        (gridMeasure P).map (fun (ω : GridSpace (Site l) n Ωs) (k : Fin (nc + 1)) x =>
          gridX g γ (e k) ω x) S := (Measure.map_apply hFm hSm).symm
    rw [h1, hlaw, Measure.map_apply hCm hSm]
    refine le_trans (measure_mono ?_) hcoarse
    rintro ω ⟨t, ht, hnode, hbad⟩
    have hZ : ∀ t', (k₀ : ℕ) + t' ≤ nc →
        ZY (fun (k : Fin (nc + 1)) x => gridX gc γ k ω x) t' = XC ω t' := fun t' ht' => by
      simp only [ZY, XC, hix _ ht']
    refine ⟨t, ht, fun t' ht' => ?_, ?_⟩
    · have := hnode t' ht'
      rwa [hZ t' (by omega)] at this
    · rwa [hZ t ht] at hbad
  -- the oscillation between two coarse nodes
  set ρ : ℝ := Ng ^ (-37 : ℝ) / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  let O : Set (GridSpace (Site l) n Ωs) := ⋃ q : Fin (nc + 1) × Site l,
    {ω | ∃ i ≤ n, ((e q.1 : Fin (n + 1)) : ℕ) ≤ i ∧ gridTime g i - gridTime g (e q.1) ≤ 2 * h ∧
      ρ ≤ |gridX g γ i ω q.2 - gridX g γ (e q.1) ω q.2|}
  have hO : gridMeasure P O ≤ ENNReal.ofReal (M ^ (-D)) := by
    have h1 : ∀ q : Fin (nc + 1) × Site l, gridMeasure P
        {ω : GridSpace (Site l) n Ωs | ∃ i ≤ n, ((e q.1 : Fin (n + 1)) : ℕ) ≤ i ∧
          gridTime g i - gridTime g (e q.1) ≤ 2 * h ∧
          ρ ≤ |gridX g γ i ω q.2 - gridX g γ (e q.1) ω q.2|} ≤
        ENNReal.ofReal (2 * Real.exp (-Ng)) := fun q => by
      refine (cp_osc_one P g hγ (show 0 < 2 * h by positivity) hρ0.le (e q.1) q.2).trans
        (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) two_pos.le
      rw [neg_div]
      exact neg_le_neg (hw3 γ hγ hγ1)
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun q _ => h1 q).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : M ^ (-D) ≥ Ng ^ (-D) := Real.rpow_le_rpow_of_nonpos hM0' hMNg (by linarith)
    refine le_trans ?_ h2
    push_cast
    rw [hcard]
    exact hcount
  have hsum : ENNReal.ofReal (3 * M ^ (-D)) = ENNReal.ofReal (2 * M ^ (-D)) +
      ENNReal.ofReal (M ^ (-D)) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum]
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add hSf hO))
  rintro ω ⟨i, hai, hib, hnode, hbad⟩
  by_contra hcon
  rw [Set.mem_union, not_or] at hcon
  obtain ⟨hnS, hnO⟩ := hcon
  obtain ⟨t, hkt, hti, hst⟩ := hcov i hai hib
  have hae : ∀ s : Fin (nc + 1), k₀ ≤ s → a ≤ ((e s : Fin (n + 1)) : ℕ) := fun s hs => by
    rw [← hek₀]; exact Fin.le_def.1 (hemb.mono.monotone hs)
  have hkt' : (k₀ : ℕ) + ((t : ℕ) - k₀) = t := by have := Fin.le_def.1 hkt; omega
  have htn : (t : ℕ) ≤ nc := Nat.lt_succ_iff.1 t.isLt
  have hZe : ∀ s : ℕ, (k₀ : ℕ) + s ≤ nc →
      ZY (fun (k : Fin (nc + 1)) x => gridX g γ (e k) ω x) s = X ω (e (ix (k₀ + s))) := fun s _ =>
          by
    simp only [ZY, X, hek₀]
  have htgc : ∀ s : ℕ, (k₀ : ℕ) + s ≤ nc →
      gridTime gc (k₀ + s) = gridTime g (e (ix (k₀ + s))) := fun s hs => by
    rw [← htc, hix _ hs]
  have hixt : ix (k₀ + ((t : ℕ) - k₀)) = t := Fin.ext (by rw [hkt', hix _ htn])
  -- the bound at the coarse node
  have hbd : OpNormLe (Mf (X ω (e t), gridTime g (e t)))
      (4 * L1 * Real.exp (Hs * (gridTime g (e t) - gridTime g a))) := by
    by_contra hn
    refine hnS ⟨(t : ℕ) - k₀, by omega, fun t' ht' => ?_, ?_⟩
    · have h1 : (k₀ : ℕ) + t' ≤ nc := by omega
      rw [hZe t' h1, htgc t' h1]
      have h2 : ix (k₀ + t') < t := Fin.lt_def.2 (by rw [hix _ h1]; omega)
      refine hnode _ (hae _ (Fin.le_def.2 (by rw [hix _ h1]; omega))) ?_
      exact lt_of_lt_of_le (Fin.lt_def.1 (hemb.mono h2)) hti
    · rw [hZe _ (by omega), htgc _ (by omega), hixt, hk₀t]
      exact hn
  have hEt := hexp1 _ (hae t hkt)
  have hEi : Real.exp (Hs * (gridTime g (e t) - gridTime g a)) ≤
      Real.exp (Hs * (gridTime g i - gridTime g a)) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hHs.le)
    linarith [hmono hti]
  have hE0 := Real.exp_pos (Hs * (gridTime g (e t) - gridTime g a))
  rcases hti.eq_or_lt with h1 | h1
  · rw [h1] at hbd
    refine hbad (cp_op_mono ?_ (by positivity) hbd)
    have := Real.exp_pos (Hs * (gridTime g i - gridTime g a))
    nlinarith
  · have hN := hnode _ (hae t hkt) h1
    have hosc : ∀ y, |gridX g γ i ω y - gridX g γ (e t) ω y| < ρ := fun y => by
      by_contra hlt
      exact hnO (Set.mem_iUnion.2 ⟨(t, y), i, hib.trans hbn, hti, hst, not_lt.1 hlt⟩)
    have hLt : 4 * L1 * Real.exp (Hs * (gridTime g (e t) - gridTime g a)) ≤ Ng := by
      refine le_trans ?_ hn3
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      have h2 : gridTime g (e t) ≤ gridTime g b := hmono (hti.trans hib)
      nlinarith
    obtain ⟨-, -, hM'⟩ := hnear l H0 E γ Ng (X ω (e t), gridTime g (e t)) (X ω i, gridTime g i) hH
        hγ
      hγ1 (hMV.trans hMNg) hlN (stb_time_nonneg g _) (stb_time_nonneg g _) (by
        refine le_trans (inv_anti₀ (mul_pos hγ (Real.exp_pos _)) ?_) hrv
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
          (neg_le_neg (hmono (hti.trans hib)))) hγ.le) hN.dom hN.gate.gap hN.cap (by
        have h2 : ‖X ω i - X ω (e t)‖ ≤ ρ := by
          refine (pi_norm_le_iff_of_nonneg hρ0.le).2 fun y => ?_
          have e2 : (X ω i - X ω (e t)) y = gridX g γ i ω y - gridX g γ (e t) ω y := by
            simp only [X, Pi.sub_apply, Pi.add_apply]
            ring
          rw [e2, Real.norm_eq_abs]
          exact (hosc y).le
        have h3 : |gridTime g i - gridTime g (e t)| ≤ ρ := by
          rw [abs_of_nonneg (sub_nonneg.2 (hmono hti))]
          exact hst.trans hw2
        change ‖X ω i - X ω (e t)‖ + |gridTime g i - gridTime g (e t)| ≤ _
        have h4 : ρ + ρ = Ng ^ (-37 : ℝ) := by rw [hρ]; ring
        linarith)
    refine hbad (cp_op_mono ?_ (by positivity) (hM' φ r _ (fun y => (hr y).1) (fun y => (hr y).2)
      (by positivity) hLt hbd))
    nlinarith

end Fine

/-! ### Windows with a random base matrix -/

/-- The statement of the trace estimate on one window `[a, b]` of a stage for the base matrix `H₀`,
a path `X` of potentials and the frozen exponent `φ`, scale `r` and masses `w`: if `‖M‖ ≤ L` at `a`,
then `‖M‖ ≤ 5Le^{H_*(s_i − s_a)}` at every node `i ≤ b` within time `2` of `a` such that the node
conditions hold at the nodes of `[a, i)`. -/
def ConjActiveProb_Win {n : ℕ} (H0 : Matrix (Site l) (Site l) ℂ) (E γ : ℝ) (g : GridNodes n)
    (X : ℕ → Site l → ℝ) (a b : ℕ) (φ r w : Site l → ℝ) (κ σ V₀ ε V L Hs : ℝ) : Prop :=
  OpNormLe (conjActiveDil_M (stateData' H0 E γ (X a, gridTime g a)) φ r) L →
  ∀ i, a ≤ i → i ≤ b → gridTime g i - gridTime g a ≤ 2 →
    (∀ i', a ≤ i' → i' < i →
      ConjActiveProb_Node H0 E γ φ r w κ σ V₀ ε V (X i', gridTime g i')) →
    OpNormLe (conjActiveDil_M (stateData' H0 E γ (X i, gridTime g i)) φ r)
      (5 * L * Real.exp (Hs * (gridTime g i - gridTime g a)))

/-- The statement on a window is measurable when the base matrix and the path up to its end are. -/
theorem conjActiveProb_win_meas {α : Type*} {mα : MeasurableSpace α} {n : ℕ}
    {H : α → {H : Matrix (Site l) (Site l) ℂ // RealSym H}} {X : ℕ → α → Site l → ℝ}
    {E γ : ℝ} (hγ : 0 < γ) (g : GridNodes n) {a b : ℕ} (hab : a ≤ b) (hH : Measurable H)
    (hX : ∀ i ≤ b, Measurable (X i)) (φ r w : Site l → ℝ) (κ σ V₀ ε V L Hs : ℝ) :
    MeasurableSet {x | ConjActiveProb_Win (H x).val E γ g (fun i => X i x) a b φ r w κ σ V₀ ε V L
      Hs} := by
  have hp : ∀ i ≤ b, Measurable fun x => (H x, X i x) := fun i hi => hH.prodMk (hX i hi)
  have hM : ∀ i ≤ b, ∀ t, MeasurableSet {x | OpNormLe (conjActiveDil_M (stateData' (H x).val E γ
      (X i x, gridTime g i)) φ r) t} := fun i hi t =>
    hp i hi (conjActiveProb_M_meas (l := l) (E := E) hγ φ r (gridTime g i) t)
  have hN : ∀ i ≤ b, MeasurableSet {x | ConjActiveProb_Node (H x).val E γ φ r w κ σ V₀ ε V
      (X i x, gridTime g i)} := fun i hi =>
    hp i hi (conjActiveProb_node_meas (l := l) (E := E) hγ φ r w κ σ V₀ ε V (gridTime g i))
  have himp : ∀ {p : Prop} {q : α → Prop}, (p → MeasurableSet {x | q x}) →
      MeasurableSet {x | p → q x} := fun {p q} h => by
    by_cases hp : p
    · simpa only [hp, true_implies] using h hp
    · simp only [hp, false_implies, Set.ofPred_true]
      exact MeasurableSet.univ
  have e : {x | ConjActiveProb_Win (H x).val E γ g (fun i => X i x) a b φ r w κ σ V₀ ε V L Hs} =
      {x | OpNormLe (conjActiveDil_M (stateData' (H x).val E γ (X a x, gridTime g a)) φ r) L}ᶜ ∪
      ⋂ i : ℕ, {x | a ≤ i → i ≤ b → gridTime g i - gridTime g a ≤ 2 →
        x ∈ (⋂ i' : ℕ, {x | a ≤ i' → i' < i → ConjActiveProb_Node (H x).val E γ φ r w κ σ V₀ ε V
          (X i' x, gridTime g i')})ᶜ ∪ {x | OpNormLe (conjActiveDil_M (stateData' (H x).val E γ
            (X i x, gridTime g i)) φ r) (5 * L * Real.exp (Hs * (gridTime g i - gridTime g a)))}} :=
                by
    ext x
    simp only [ConjActiveProb_Win, Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff,
      Set.mem_iInter, ← imp_iff_not_or]
  rw [e]
  refine (hM a hab L).compl.union (MeasurableSet.iInter fun i => himp fun _ => himp fun hib =>
    himp fun _ => ?_)
  exact (MeasurableSet.iInter fun i' => himp fun _ => himp fun hi' => hN i' (by omega)).compl.union
    (hM i hib _)

private theorem cp_random (κ : ℝ) (hκ : 1 ≤ κ) :
    ∃ Hs : ℝ, 0 < Hs ∧ ∃ C : ℝ, 0 < C ∧
    ∀ χ L1 Cdim D K : ℝ, 0 < χ → χ ≤ 1 → 0 < L1 → 0 < D → 1 ≤ K → Cdim ≤ K →
    ∃ Ag M0 : ℝ, 0 ≤ Ag ∧ 1 ≤ M0 ∧
      ∀ (M : ℝ) (l : ℕ) [NeZero l] (γ : ℝ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (a b : ℕ)
      (H : GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H})
      (E : ℝ) (φ r w : Site l → ℝ) (σ V₀ ε : ℝ),
      M0 ≤ M → 0 < γ → γ ≤ 1 → 2 * (l : ℝ) ^ 2 ≤ M ^ Cdim → g.mesh ≤ M ^ (-Ag) →
      a ≤ b → b ≤ n → gridTime g b ≤ M → (remVar γ (gridTime g b))⁻¹ ≤ M ^ K →
      Measurable[gridPast a] H →
      (∀ y, 0 < r y ∧ (M ^ K)⁻¹ ≤ r y ^ 2) → (∀ y, 0 < w y ∧ (M ^ K)⁻¹ ≤ w y) →
      0 ≤ σ → σ ≤ M ^ (-χ) → 0 ≤ V₀ →
      κ * (V₀ + C * Real.sqrt ε) ≤ 1 / (4 * L1 * Real.exp (2 * Hs)) →
      Return.JointFailureBound (gridMeasure P) (gridPast a)
        {ω | ConjActiveProb_Win (H ω).val E γ g (fun i => gridX g γ i ω) a b φ r w κ σ V₀ ε (M ^ K)
          L1 Hs}ᶜ (3 * M ^ (-D)) := by
  classical
  obtain ⟨Hs, hHs, C, hC, hfine⟩ := cp_fine κ hκ
  refine ⟨Hs, hHs, C, hC, fun χ L1 Cdim D K hχ hχ1 hL1 hD hK hCK => ?_⟩
  obtain ⟨Ag, M0, hAg, hM01, hF⟩ := hfine χ L1 Cdim D K hχ hχ1 hL1 hD hK hCK
  refine ⟨Ag, M0, hAg, hM01, ?_⟩
  intro M l _ γ n Ωs _ P _ g a b H E φ r w σ V₀ ε hM hγ hγ1 hdim hmesh hab hbn hsM hrv hHm hr hw
    hσ hσM hV₀ hκ' A hA
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  -- the path as a function of the start and the draws after it
  let pth : ℕ → ({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ)) ×
      (Fin (b - a) → Site l → ℝ) → Site l → ℝ := fun i q =>
    q.1.2 + fun y => ∑ j : Fin (b - a), if a + (j : ℕ) < i then
      Real.sqrt (g.stepVarN γ (a + j)) * q.2 j y else 0
  let S : Set (({H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ)) ×
      (Fin (b - a) → Site l → ℝ)) :=
    {q | ConjActiveProb_Win q.1.1.val E γ g (fun i => pth i q) a b φ r w κ σ V₀ ε (M ^ K) L1 Hs}ᶜ
  have hpm : ∀ i, Measurable (pth i) := fun i => by
    refine (measurable_snd.comp measurable_fst).add (measurable_pi_iff.2 fun y => ?_)
    refine Finset.measurable_sum _ fun j _ => ?_
    have h1 : Measurable fun W : Fin (b - a) → Site l → ℝ => W j y :=
      (measurable_pi_apply y).comp (measurable_pi_apply j)
    split_ifs
    · exact (h1.comp measurable_snd).const_mul _
    · exact measurable_const
  have hSm : MeasurableSet S :=
    (conjActiveProb_win_meas hγ g hab (measurable_fst.comp measurable_fst) (fun i _ => hpm i)
      φ r w κ σ V₀ ε (M ^ K) L1 Hs).compl
  have hpath : ∀ (h : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (z : Site l → ℝ)
      (ω : GridSpace (Site l) n Ωs), ∀ i, a ≤ i → i ≤ b →
      pth i ((h, z), fun j : Fin (b - a) => drawAt ω (a + j)) =
        z + fun y => gridX g γ i ω y - gridX g γ a ω y := by
    intro h z ω i hai hib
    simp only [pth]
    congr 1
    funext y
    rw [cp_gridX_sum g γ a ω y i hai, Fin.sum_univ_eq_sum_range (fun j => if a + j < i then
      Real.sqrt (g.stepVarN γ (a + j)) * drawAt ω (a + j) y else 0)]
    have e1 : Finset.range i = Finset.range a ∪ Finset.Ico a i := by
      ext j
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdj : Disjoint (Finset.range a) (Finset.Ico a i) := by
      refine Finset.disjoint_left.2 fun j h1 h2 => ?_
      have := Finset.mem_range.1 h1
      have := (Finset.mem_Ico.1 h2).1
      omega
    rw [e1, Finset.sum_union hdj, Finset.sum_eq_zero (fun j hj => ite_eq_right
      (not_le.2 (Finset.mem_range.1 hj))), zero_add, Finset.sum_Ico_eq_sum_range]
    have h2 : i - a ≤ b - a := by omega
    rw [← Finset.sum_subset (Finset.range_mono h2)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.1 hj
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
    · intro j _ hj
      exact ite_eq_right fun h => hj (Finset.mem_range.2 (by omega))
  -- the path of the process
  have hproc : ∀ (h : {H : Matrix (Site l) (Site l) ℂ // RealSym H}) (z : Site l → ℝ)
      (ω : GridSpace (Site l) n Ωs), ((h, z), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S ↔
      ¬ ConjActiveProb_Win h.val E γ g (fun i => z + fun y => gridX g γ i ω y - gridX g γ a ω y) a b
        φ r w κ σ V₀ ε (M ^ K) L1 Hs := by
    intro h z ω
    have key : ConjActiveProb_Win h.val E γ g
        (fun i => pth i ((h, z), fun j : Fin (b - a) => drawAt ω (a + j))) a b
        φ r w κ σ V₀ ε (M ^ K) L1 Hs ↔ ConjActiveProb_Win h.val E γ g
        (fun i => z + fun y => gridX g γ i ω y - gridX g γ a ω y) a b
        φ r w κ σ V₀ ε (M ^ K) L1 Hs := by
      simp only [ConjActiveProb_Win]
      rw [hpath h z ω a le_rfl hab]
      refine imp_congr_right fun _ => forall_congr' fun i => forall_congr' fun hai =>
        forall_congr' fun hib => imp_congr_right fun _ => ?_
      rw [hpath h z ω i hai hib]
      refine imp_congr_left (forall_congr' fun i' => forall_congr' fun h1 =>
        forall_congr' fun h2 => ?_)
      rw [hpath h z ω i' h1 (by omega)]
    exact not_congr key
  have hXa : Measurable[gridPast a] fun ω : GridSpace (Site l) n Ωs => gridX g γ a ω :=
    stp_gridX_measurable g γ le_rfl
  have hYm : Measurable[gridPast a] fun ω : GridSpace (Site l) n Ωs => (H ω, gridX g γ a ω) :=
    hHm.prodMk hXa
  have hset : {ω : GridSpace (Site l) n Ωs | ConjActiveProb_Win (H ω).val E γ g
      (fun i => gridX g γ i ω) a b φ r w κ σ V₀ ε (M ^ K) L1 Hs}ᶜ =
      {ω | ((H ω, gridX g γ a ω), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S} := by
    ext ω
    change _ ↔ ((H ω, gridX g γ a ω), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S
    rw [hproc]
    have e : (fun i => gridX g γ a ω + fun y => gridX g γ i ω y - gridX g γ a ω y) =
        fun i => gridX g γ i ω := by
      funext i y
      simp
    rw [e]
    rfl
  rw [hset, param_condEvent P a (b - a) (by omega) _ hYm S hSm A hA]
  -- the bound for fixed data
  have hprob : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
    unfold gridMeasure; infer_instance
  have hsec : ∀ y : {H : Matrix (Site l) (Site l) ℂ // RealSym H} × (Site l → ℝ),
      (Measure.pi fun _ : Fin (b - a) => stdGauss (Site l)) {w | (y, w) ∈ S} ≤
        ENNReal.ofReal (3 * M ^ (-D)) := by
    rintro ⟨h, z⟩
    have h1 := param_condEvent P a (b - a) (by omega) (fun _ => (h, z)) measurable_const S hSm
      Set.univ (@MeasurableSet.univ _ (gridPast a))
    rw [Set.univ_inter, setLIntegral_univ, lintegral_const, measure_univ, mul_one] at h1
    rw [← h1]
    by_cases hst : OpNormLe (conjActiveDil_M (stateData' h.val E γ (z, gridTime g a)) φ r) L1
    swap
    · have e : {ω : GridSpace (Site l) n Ωs |
          ((h, z), fun j : Fin (b - a) => drawAt ω (a + j)) ∈ S} = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.2 fun ω hω => ?_
        refine (hproc h z ω).1 hω fun h0 => absurd ?_ hst
        have e2 : (z + fun y => gridX g γ a ω y - gridX g γ a ω y) = z := by
          funext y
          simp
        simp only [e2] at h0
        exact h0
      rw [e, measure_empty]
      exact zero_le
    set b' := Nat.findGreatest (fun i => gridTime g i - gridTime g a ≤ 2) b with hb'
    have hab' : a ≤ b' := Nat.le_findGreatest hab (by rw [sub_self]; norm_num)
    have hb'b : b' ≤ b := Nat.findGreatest_le b
    have hb'2 : gridTime g b' - gridTime g a ≤ 2 :=
      Nat.findGreatest_spec (P := fun i => gridTime g i - gridTime g a ≤ 2) hab
        (by rw [sub_self]; norm_num)
    have h2 := hF M l γ n Ωs P g a b' z h.val E φ r w σ V₀ ε hM hγ hγ1 hdim hmesh hab'
        (hb'b.trans hbn)
      hb'2 ((hmono hb'b).trans hsM) (by
        refine le_trans (inv_anti₀ (mul_pos hγ (Real.exp_pos _)) ?_) hrv
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hmono hb'b))) hγ.le)
            h.property hr hw
      hσ hσM hV₀ hκ' hst
    refine le_trans (measure_mono ?_) h2
    intro ω hω
    have h3 := (hproc h z ω).1 hω
    simp only [ConjActiveProb_Win] at h3
    push Not at h3
    obtain ⟨-, i, hai, hib, hi2, hnode, hbad⟩ := h3
    exact ⟨i, hai, Nat.le_findGreatest hib hi2, hnode, hbad⟩
  refine (lintegral_mono fun ω => hsec (H ω, gridX g γ a ω)).trans (le_of_eq ?_)
  rw [setLIntegral_const]

/-! ### The stage tests of the trace estimate -/

/-- A state with the constants `K = 𝔪/Y` and `β = Y²γe^{−s}`, `γ = 1/𝔪`, of the process (11.1) at
time `s`. The weights of §14.6 depend on the state only through these constants. -/
def conjActiveProb_ref (l : ℕ) [NeZero l] (𝔪 Y s : ℝ) : RespData l :=
  ⟨1 / (1 / 𝔪 * Y), Y ^ 2 * remVar (1 / 𝔪) s, 0, 0⟩

/-- The exponent `σaζ^b(F/(ℓR))^b` of the weight `W` of §14.6 at time `s` of a stage that starts at
`s₁`, with the ramp value `ζ(s)` and the length factor `R` of (14.1) [wa:caps]. -/
def conjActiveProb_phi (𝔪 𝔟 Y ζm a b s₁ s σ : ℝ) (F : Site l → ℝ) : Site l → ℝ :=
  conjActiveCol_phi (conjActiveProb_ref l 𝔪 Y s) a (zetaRamp ζm s₁ s) b
    (capLen 𝔟 (dExp * Real.log 𝔟) s) σ F

/-- The start of the window `e` of a stage `[k_a, k_b]`: the first node at least `5e/8` after the
start of the stage, or its last node. -/
def conjActiveProb_start {n : ℕ} (g : GridNodes n) (ka kb e : ℕ) : ℕ :=
  sInf {i | ka ≤ i ∧ (kb ≤ i ∨ gridTime g ka + 5 / 8 * e ≤ gridTime g i)}

section Tests

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The tests of the trace estimate for (14.14) [wa:trace] in stage `j` (§14.6): on each of the
first `N_w` windows of the stage, for every distance function `F` of the family and both signs, the
bound `‖M‖ ≤ 5Le^{H_*(s − i)}` holds as long as the node conditions do, for the exponent, the scale
`√(Yβ)` and the masses `Y²β` frozen at the start `i` of the window. The parameters of the node
conditions are `κ = 40`, `𝔟^{−d/1000}`, `C(1 + log 𝔪)𝔟^{−d/24}` and `𝔟^{−d/12}`. -/
def conjActiveProb_test (E 𝔪 𝔟 B₀ ζm a b C L Hs : ℝ) (Nw : ℕ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ))
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (j : ℕ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ e < Nw, ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    let q := conjActiveProb_start g (k j) (k (j + 1)) e
    ConjActiveProb_Win (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) g (fun i => gridX g (1 / 𝔪) i ω) q
      (k (j + 1)) (conjActiveProb_phi 𝔪 𝔟 m.im ζm a b (gridTime g (k j)) (gridTime g q) σ F)
      (fun _ => Real.sqrt (m.im * remVar (1 / 𝔪) (gridTime g q)))
      (fun _ => m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q)) 40 (𝔟 ^ (-(dExp / 1000)))
      (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62)) L Hs}

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The window starts of a stage: they lie in the stage, a node at least `5e/8` after the start of
the stage is not before the start `e`, and a start before the last node is at time at least `5e/8`
and at most `5e/8` plus the mesh. -/
theorem conjActiveProb_start_spec (g : GridNodes n) {ka kb : ℕ} (hab : ka ≤ kb) (e : ℕ) :
    ka ≤ conjActiveProb_start g ka kb e ∧ conjActiveProb_start g ka kb e ≤ kb ∧
      (∀ i, ka ≤ i → gridTime g ka + 5 / 8 * e ≤ gridTime g i → conjActiveProb_start g ka kb e ≤ i)
          ∧
      (conjActiveProb_start g ka kb e < kb →
        gridTime g ka + 5 / 8 * e ≤ gridTime g (conjActiveProb_start g ka kb e)) ∧
      gridTime g (conjActiveProb_start g ka kb e) ≤ gridTime g ka + 5 / 8 * e + g.mesh := by
  set S : Set ℕ := {i | ka ≤ i ∧ (kb ≤ i ∨ gridTime g ka + 5 / 8 * e ≤ gridTime g i)} with hS
  have hne : S.Nonempty := ⟨kb, hab, Or.inl le_rfl⟩
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  have hle : ∀ i ∈ S, sInf S ≤ i := fun i hi => Nat.sInf_le hi
  have hm0 : 0 ≤ g.mesh := by
    have h1 := stb_step_le_mesh g 0
    have h2 := stb_time_mono g (Nat.zero_le 1)
    linarith
  change ka ≤ sInf S ∧ sInf S ≤ kb ∧ (∀ i, ka ≤ i → _ → sInf S ≤ i) ∧ (sInf S < kb → _) ∧
    gridTime g (sInf S) ≤ _
  refine ⟨hmem.1, hle _ ⟨hab, Or.inl le_rfl⟩, fun i h1 h2 => hle i ⟨h1, Or.inr h2⟩,
    fun h => hmem.2.resolve_left (not_le.2 h), ?_⟩
  rcases hmem.1.eq_or_lt with h | h
  · rw [← h]
    have : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    linarith
  · have h1 : sInf S - 1 ∉ S := fun h2 => by
      have := hle _ h2
      omega
    have h2 : gridTime g (sInf S - 1) < gridTime g ka + 5 / 8 * e := by
      by_contra hn
      exact h1 ⟨by omega, Or.inr (not_lt.1 hn)⟩
    have h3 := stb_step_le_mesh g (sInf S - 1)
    rw [Nat.sub_add_cancel (by omega)] at h3
    linarith

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The base matrix of a stage is measurable for the past at the start of the stage. -/
private theorem cp_base_meas [∀ k, MeasurableSpace (Ωs k)] (Y : ℝ)
    (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) (k : ℕ → ℕ) (hk : Monotone k)
    (hℰ : ∀ j, Measurable[gridPast (k j)] (ℰ j)) (j : ℕ) :
    Measurable[gridPast (k j)] fun ω => stageBaseE Y ℰ ω (j + 1) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
  refine stp_meas_matrix.2 fun x z => ?_
  have e : (fun ω => stageBaseE Y ℰ ω (j + 1) x z) = fun ω => hopping l x z +
      ((Y⁻¹ : ℝ) : ℂ) * ((∑ j' ∈ Finset.range (j + 1), ℰ j' ω x z : ℝ) : ℂ) := by
    funext ω
    simp only [stageBaseE, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.sum_apply,
      smul_eq_mul]
  rw [e]
  refine measurable_const.add ((Complex.measurable_ofReal.comp ?_).const_mul _)
  refine Finset.measurable_sum _ fun j' hj' => ?_
  have h1 : Measurable (ℰ j') := (hℰ j').mono
    (gridPast_mono (hk (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj')))) le_rfl
  exact (measurable_pi_apply z).comp ((measurable_pi_apply x).comp h1)

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The tests of stage `j` read the corrections of the joins up to `j` only. -/
theorem conjActiveProb_causal (E 𝔪 𝔟 B₀ ζm a b C L Hs : ℝ) (Nw : ℕ) (m : ℂ) (g : GridNodes n)
    (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ)) :
    TestCausalE (Ω := GridSpace (Site l) n Ωs)
      (conjActiveProb_test E 𝔪 𝔟 B₀ ζm a b C L Hs Nw m g k Fam) := by
  intro ℰ ℰ' j ω h
  have e : stageBaseE m.im ℰ ω (j + 1) = stageBaseE m.im ℰ' ω (j + 1) := by
    simp only [stageBaseE]
    rw [Finset.sum_congr rfl fun j' hj' => h j' (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj'))]
  simp only [conjActiveProb_test, Set.mem_ofPred_eq, e]

set_option maxHeartbeats 1000000 in
-- the proof has many hypotheses in context
/-- The tests of the trace estimate for (14.14) [wa:trace] form a test family (§14.6): they are
causal in the corrections, measurable for the past at the end of the stage, and fail with
conditional probability at most `𝔪^{−D_*}/64` given the past at its start, for `L` and the number of
windows fixed, `𝔪` large and a fine grid, uniformly in the number of nodes. `H_*` is an absolute
constant. -/
theorem conjActiveProb_prob :
    ∃ Hs : ℝ, 0 < Hs ∧ ∀ (c₀ Ab B₀ DS CF L₀ C L : ℝ) (Nw : ℕ), 0 < c₀ → 1 ≤ Ab → 0 ≤ B₀ →
      0 ≤ DS → 0 ≤ C → 0 < L →
    ∃ Ag₀ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 32 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n)
      (E ρ Cc Ag ζm a b : ℝ) (N : ℕ) (k : ℕ → ℕ) (Fam : Finset (Site l → ℝ)),
      Ag₀ ≤ Ag → g.MeshCond ((l : ℝ) ^ 2) Ag →
      IsStageDiv g L₀ (dExp * Real.log 𝔟) (60 * Real.log 𝔪) N k → (Fam.card : ℝ) ≤ (l : ℝ) ^ CF →
      StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 𝔟 ρ m g k N 2 Cc)
        (conjActiveProb_test E 𝔪 𝔟 B₀ ζm a b C L Hs Nw m g k Fam) := by
  classical
  obtain ⟨Hs, hHs, C', hC', hrand⟩ := cp_random 40 (by norm_num)
  refine ⟨Hs, hHs, fun c₀ Ab B₀ DS CF L₀ C L Nw hc₀ hAb hB₀ hDS hC hL => ?_⟩
  set χ : ℝ := dExp / (1000 * Ab) with hχ
  have hd0 : (0 : ℝ) < dExp := by norm_num [dExp]
  have hd1 : (dExp : ℝ) ≤ 1 := by norm_num [dExp]
  have hχ0 : 0 < χ := by positivity
  have hχ1 : χ ≤ 1 := by
    rw [hχ, div_le_one (by positivity)]
    linarith
  set D : ℝ := DS + (B₀ + 1) * |CF| + 3 with hD
  have hBF : 0 ≤ (B₀ + 1) * |CF| := by positivity
  have hD0 : 0 < D := by positivity
  obtain ⟨Ag, M0, hAg0, hM01, hR⟩ := hrand χ L (2 * B₀ + 3) D (2 * B₀ + 62) hχ0 hχ1 hL hD0
    (by linarith) (by linarith)
  obtain ⟨𝔪₁, -, hscal⟩ := conjActiveDil_scalar Ab 40 C C' L Hs hAb (by norm_num) hC hC'.le hL
  obtain ⟨N1, -, hN1⟩ := cp_num 0 60 0
  refine ⟨Ag, max (max (max M0 𝔪₁) (max N1 384)) (max (max (1 / c₀) (1 / c₀ ^ 2)) Nw),
    hM01.trans (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟0 h𝔪𝔟 l _ hl32 hlB m hY n Ωs _ P _ g E ρ Cc Ag' ζm a b N k Fam hAg' hmesh hdiv
    hFam
  have h1 : M0 ≤ 𝔪 := (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans h𝔪
  have h2 : 𝔪₁ ≤ 𝔪 := (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)).trans
      h𝔪
  have h3 : N1 ≤ 𝔪 := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans
      h𝔪
  have h384 : 384 ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _)).trans h𝔪
  have hc1 : 1 / c₀ ≤ 𝔪 :=
    (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have hc2 : 1 / c₀ ^ 2 ≤ 𝔪 :=
    (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)).trans h𝔪
  have hNw : (Nw : ℝ) ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
  have hY0 : 0 < m.im := hc₀.trans_le hY
  obtain ⟨hs1, hs2, -⟩ := hscal 𝔪 𝔟 h2 h𝔟0 h𝔪𝔟
  have hk : StrictMono k := hdiv.1
  have hl0 : (1 : ℝ) ≤ l := (one_le_pow₀ h𝔪1).trans hl32
  have hdim : 2 * (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 3) := by
    have e1 : 𝔪 ^ (2 * B₀ + 3) = 𝔪 * (𝔪 ^ (B₀ + 1)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      nth_rewrite 2 [← Real.rpow_one 𝔪]
      rw [← Real.rpow_add h𝔪0]
      norm_num
      ring_nf
    rw [e1]
    exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) hlB 2) (by positivity) h𝔪0.le
  have hmesh' : g.mesh ≤ 𝔪 ^ (-Ag) := by
    have hl2 : 𝔪 ≤ (l : ℝ) ^ 2 :=
      ((le_self_pow₀ h𝔪1 (by norm_num)).trans hl32).trans (le_self_pow₀ hl0 (by norm_num))
    refine hmesh.trans ?_
    calc ((l : ℝ) ^ 2) ^ (-Ag') ≤ ((l : ℝ) ^ 2) ^ (-Ag) :=
          Real.rpow_le_rpow_of_exponent_le (h𝔪1.trans hl2) (by linarith)
      _ ≤ 𝔪 ^ (-Ag) := Real.rpow_le_rpow_of_nonpos h𝔪0 hl2 (by linarith)
  -- the remaining variance at the nodes of the stages
  have hrem : ∀ q, q ≤ k N → 𝔪 ^ (-(61 : ℝ)) ≤ remVar (1 / 𝔪) (gridTime g q) := by
    intro q hq
    have h5 : gridTime g q ≤ 60 * Real.log 𝔪 := (stb_time_mono g hq).trans hdiv.2.2.2.1.le
    have h6 : Real.exp (-(60 * Real.log 𝔪)) = 𝔪 ^ (-(60 : ℝ)) := by
      rw [Real.rpow_def_of_pos h𝔪0]
      congr 1
      ring
    have h7 : 𝔪 ^ (-(61 : ℝ)) = 1 / 𝔪 * 𝔪 ^ (-(60 : ℝ)) := by
      rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
      norm_num
    rw [h7, remVar, ← h6]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h5)) hγ.le
  have h61 : 0 < 𝔪 ^ (-(61 : ℝ)) := Real.rpow_pos_of_pos h𝔪0 _
  have hK : (𝔪 ^ (2 * B₀ + 62))⁻¹ ≤ 𝔪⁻¹ * 𝔪 ^ (-(61 : ℝ)) := by
    rw [← Real.rpow_neg h𝔪0.le, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪0]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have hrw : ∀ q, q ≤ k N →
      (0 < Real.sqrt (m.im * remVar (1 / 𝔪) (gridTime g q)) ∧
        (𝔪 ^ (2 * B₀ + 62))⁻¹ ≤ Real.sqrt (m.im * remVar (1 / 𝔪) (gridTime g q)) ^ 2) ∧
      (0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) ∧
        (𝔪 ^ (2 * B₀ + 62))⁻¹ ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q)) := by
    intro q hq
    have h5 := hrem q hq
    have h6 : 0 < remVar (1 / 𝔪) (gridTime g q) := h61.trans_le h5
    have h7 : 𝔪⁻¹ ≤ m.im := by
      rw [← one_div]
      exact ((one_div_le hc₀ h𝔪0).1 hc1).trans hY
    have h8 : 𝔪⁻¹ ≤ m.im ^ 2 := by
      rw [← one_div]
      exact ((one_div_le (by positivity) h𝔪0).1 hc2).trans (pow_le_pow_left₀ hc₀.le hY 2)
    refine ⟨⟨Real.sqrt_pos.2 (by positivity), ?_⟩, by positivity, ?_⟩
    · rw [Real.sq_sqrt (by positivity)]
      exact hK.trans (mul_le_mul h7 h5 h61.le hY0.le)
    · exact hK.trans (mul_le_mul h8 h5 h61.le (by positivity))
  have hs3 : 60 * Real.log 𝔪 ≤ 𝔪 := (hN1 𝔪 h3).2.1
  refine ⟨conjActiveProb_causal E 𝔪 𝔟 B₀ ζm a b C L Hs Nw m g k Fam, fun ℰ hℰ => ?_⟩
  have hadapt : CorrAdapted k ℰ := hℰ.1
  let H : ℕ → GridSpace (Site l) n Ωs → {H : Matrix (Site l) (Site l) ℂ // RealSym H} :=
    fun j ω => ⟨stageBaseE m.im ℰ ω (j + 1), passDiagTests_base_realSym m.im ℰ hadapt.1 ω (j + 1)⟩
  have hHm : ∀ j, Measurable[gridPast (k j)] (H j) := fun j => by
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k j)
    exact (cp_base_meas m.im ℰ k hk.monotone hadapt.2 j).subtype_mk
  let W : ℕ → ℕ → (Site l → ℝ) → ℝ → Set (GridSpace (Site l) n Ωs) := fun j e F σ =>
    {ω | ConjActiveProb_Win (H j ω).val E (1 / 𝔪) g (fun i => gridX g (1 / 𝔪) i ω)
      (conjActiveProb_start g (k j) (k (j + 1)) e) (k (j + 1))
      (conjActiveProb_phi 𝔪 𝔟 m.im ζm a b (gridTime g (k j))
        (gridTime g (conjActiveProb_start g (k j) (k (j + 1)) e)) σ F)
      (fun _ => Real.sqrt (m.im * remVar (1 / 𝔪)
        (gridTime g (conjActiveProb_start g (k j) (k (j + 1)) e))))
      (fun _ => m.im ^ 2 * remVar (1 / 𝔪)
        (gridTime g (conjActiveProb_start g (k j) (k (j + 1)) e))) 40 (𝔟 ^ (-(dExp / 1000)))
      (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62)) L Hs}
  have hT : ∀ j, conjActiveProb_test E 𝔪 𝔟 B₀ ζm a b C L Hs Nw m g k Fam ℰ j =
      ⋂ p : Fin Nw × {F // F ∈ Fam} × Bool, W j p.1 p.2.1.val (if p.2.2 then 1 else -1) := by
    intro j
    ext ω
    simp only [Set.mem_iInter]
    constructor
    · rintro h ⟨e, F, t⟩
      exact h e e.isLt F.val F.property _ (by cases t <;> simp)
    · intro h e he F hF σ hσ
      rcases hσ with rfl | rfl
      · exact h (⟨e, he⟩, ⟨F, hF⟩, true)
      · exact h (⟨e, he⟩, ⟨F, hF⟩, false)
  have hstart : ∀ j e, k j ≤ conjActiveProb_start g (k j) (k (j + 1)) e ∧
      conjActiveProb_start g (k j) (k (j + 1)) e ≤ k (j + 1) := fun j e =>
    ⟨(conjActiveProb_start_spec g (hk (Nat.lt_succ_self j)).le e).1,
      (conjActiveProb_start_spec g (hk (Nat.lt_succ_self j)).le e).2.1⟩
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hT j]
    refine @MeasurableSet.iInter _ _ (gridPast (k (j + 1))) _ _ fun p => ?_
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    refine conjActiveProb_win_meas hγ g (hstart j p.1).2 ?_ (fun i hi => ?_) _ _ _ _ _ _ _ _ _ _
    · exact (hHm j).mono (gridPast_mono (hk (Nat.lt_succ_self j)).le) le_rfl
    · exact stp_gridX_measurable g (1 / 𝔪) hi
  · have hjN : k (j + 1) ≤ k N := hk.monotone hj
    have hone : ∀ p : Fin Nw × {F // F ∈ Fam} × Bool,
        Return.JointFailureBound (gridMeasure P) (gridPast (k j))
          (W j p.1 p.2.1.val (if p.2.2 then 1 else -1))ᶜ (3 * 𝔪 ^ (-D)) := by
      intro p A hA
      obtain ⟨hq1, hq2⟩ := hstart j p.1
      have hq := hrw _ (hq2.trans hjN)
      have hb1 : gridTime g (k (j + 1)) ≤ 60 * Real.log 𝔪 :=
        (stb_time_mono g hjN).trans hdiv.2.2.2.1.le
      refine hR 𝔪 l (1 / 𝔪) n Ωs P g _ (k (j + 1)) (H j) E _ _ _ _ _ _ h1 hγ hγ1 hdim hmesh' hq2
        (hjN.trans hdiv.2.1) (hb1.trans hs3) ?_ ((hHm j).mono (gridPast_mono hq1) le_rfl)
        (fun _ => hq.1) (fun _ => hq.2) (Real.rpow_nonneg h𝔟0.le _) hs2 ?_ hs1 A
        (gridPast_mono hq1 _ hA)
      · refine (inv_anti₀ h61 (hrem _ hjN)).trans ?_
        rw [← Real.rpow_neg h𝔪0.le]
        exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
      · have := Real.log_nonneg h𝔪1
        have := Real.rpow_nonneg h𝔟0.le (-(dExp / 24))
        positivity
    have hun := stb_jfb_iUnion (P := gridMeasure P) (a := k j) (fun _ => by positivity) hone
    rw [hT j, Set.compl_iInter]
    refine stb_jfb_le ?_ hun
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, Fintype.card_coe, nsmul_eq_mul]
    push_cast
    have hF : (Fam.card : ℝ) ≤ 𝔪 ^ ((B₀ + 1) * |CF|) := by
      refine hFam.trans ((Real.rpow_le_rpow_of_exponent_le hl0 (le_abs_self CF)).trans ?_)
      rw [Real.rpow_mul h𝔪0.le]
      exact Real.rpow_le_rpow (by linarith) hlB (abs_nonneg _)
    have hF0 : 0 < 𝔪 ^ ((B₀ + 1) * |CF|) := Real.rpow_pos_of_pos h𝔪0 _
    have hDS0 : 0 < 𝔪 ^ (-DS) := Real.rpow_pos_of_pos h𝔪0 _
    have e1 : 𝔪 ^ (-DS) = 𝔪 * 𝔪 ^ ((B₀ + 1) * |CF|) * 𝔪 ^ (-D) * 𝔪 ^ 2 := by
      nth_rewrite 2 [← Real.rpow_one 𝔪]
      rw [← Real.rpow_natCast 𝔪 2, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0, ← Real.rpow_add h𝔪0]
      congr 1
      rw [hD]
      push_cast
      ring
    have hDD : 0 < 𝔪 ^ (-D) := Real.rpow_pos_of_pos h𝔪0 _
    have h9 : (Nw : ℝ) * Fam.card ≤ 𝔪 * 𝔪 ^ ((B₀ + 1) * |CF|) :=
      mul_le_mul hNw hF (Nat.cast_nonneg _) h𝔪0.le
    set Q := 𝔪 * 𝔪 ^ ((B₀ + 1) * |CF|) with hQ
    have hQ0 : 0 < Q := by positivity
    rw [e1, le_div_iff₀ (by norm_num)]
    have h10 : 384 ≤ 𝔪 ^ 2 := h384.trans (le_self_pow₀ h𝔪1 (by norm_num))
    calc (Nw : ℝ) * (Fam.card * 2) * (3 * 𝔪 ^ (-D)) * 64
        = (Nw * Fam.card) * (𝔪 ^ (-D) * 384) := by ring
      _ ≤ Q * (𝔪 ^ (-D) * 𝔪 ^ 2) := by gcongr
      _ = _ := by ring

end Tests

/-! ### The caps along a stage -/

/-- The node hypotheses of §14.6 at a state `d` at time `s` of a stage that starts at `s₁`: a
positive root state with the bounds (14.2) [wa:ordinary] with error at most `1/2`, and the
normalized row test (14.12) [wa:decline] at rate `δ`. -/
structure ConjActiveProb_Hyp (d : RespData l) (𝔪 𝔟 C ζm b δ τ s₁ s : ℝ) (m : ℂ) : Prop where
  root : RootState d
  ord : ∃ (d₀ : RespData l) (cr s' A B CP Δ : ℝ), Δ ≤ 1 / 2 ∧
    Ordinary d d₀ cr s' m 𝔟 (Real.log 𝔪) A B CP C Δ
  row : ∀ x, ∑ z, rowWt δ (zetaRamp ζm s₁ s) b τ
    (rDist d (capLen 𝔟 (dExp * Real.log 𝔟) s) x z) ^ 2 * d.P x z ≤ 1

/-- The Hilbert cap `‖T‖ ≤ L` of §14.6 at a state `d` at time `s` of a stage that starts at `s₁`,
for the weights of a family of distance functions and both signs. -/
def ConjActiveProb_Cap (d : RespData l) (Fam : Finset (Site l → ℝ)) (𝔟 ζm a b s₁ s L : ℝ) : Prop :=
  ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → OpNormLe (conjActiveCol_T d
    (conjActiveCol_phi d a (zetaRamp ζm s₁ s) b (capLen 𝔟 (dExp * Real.log 𝔟) s) σ F)) L

/-- The field of a state with (14.2) [wa:ordinary] and `Δ ≤ 1/2` is between `1/2` and `3/2`. -/
private theorem cp_field {d : RespData l} {m : ℂ} (hY : 0 < m.im) {Δ : ℝ} (hΔ : Δ ≤ 1 / 2)
    (h : ∀ x, ‖d.ν x - m / (m.im : ℂ)‖ ≤ Δ) (x : Site l) : 1 / 2 ≤ d.y x ∧ d.y x ≤ 3 / 2 := by
  have h1 := (Complex.abs_im_le_norm _).trans (h x)
  have h2 : (d.ν x - m / (m.im : ℂ)).im = d.y x - 1 := by
    rw [Complex.sub_im, Complex.div_ofReal_im, div_self hY.ne']
    rfl
  rw [h2, abs_le] at h1
  constructor <;> linarith [h1.1, h1.2]

/-- The step from a node with the node conditions to the next node: the next point is in the domain
of the branch, and every positive root at it is the branch. -/
theorem conjActiveProb_next : ∃ V₀ : ℝ, 1 ≤ V₀ ∧ ∀ (l : ℕ) [NeZero l]
    (H0 : Matrix (Site l) (Site l) ℂ) (E γ Y V : ℝ) (p q : (Site l → ℝ) × ℝ) (ν' : Site l → ℂ),
    RealSym H0 → 0 < γ → γ ≤ 1 → 0 < Y → V₀ ≤ V → (l : ℝ) ^ 2 ≤ V → 0 ≤ p.2 → 0 ≤ q.2 →
    (remVar γ p.2)⁻¹ ≤ V → p ∈ rootDomain' H0 E γ →
    OpNormLe (analyticQ (stateG' H0 E γ p) (remVar γ p.2)) (1 / 4) →
    FieldCap (stateData' H0 E γ p) V → ‖q.1 - p.1‖ + |q.2 - p.2| ≤ V ^ (-37 : ℝ) →
    RootState (baseData H0 E γ Y q ν') →
    q ∈ rootDomain' H0 E γ ∧ ν' = rootField' H0 E γ q ∧
      baseData H0 E γ Y q ν' = conjActiveDil_scale (stateData' H0 E γ q) Y := by
  obtain ⟨V₀, hV₀, hnear⟩ := conjActiveProb_near
  refine ⟨V₀, hV₀, ?_⟩
  intro l _ H0 E γ Y V p q ν' hH hγ hγ1 hY hV hl hp hq hβ hdom hgap hcap hpq hroot
  obtain ⟨hqd, -, -⟩ := hnear l H0 E γ V p q hH hγ hγ1 hV hl hp hq hβ hdom hgap hcap hpq
  obtain ⟨q', h1, h2, h3, h4⟩ := conjActiveDil_root hH hγ hqd
  obtain ⟨-, -, H, E', hHr, hν, -⟩ := conjActiveDil_rootState hH hγ hqd
  have hν' := passDiagData_posRoot hY q ν' hroot
  have hrem : 0 < remVar γ q.2 := mul_pos hγ (Real.exp_pos _)
  have hherm : (respHam' H0 q.1).IsHermitian := by
    refine hH.1.add ?_
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1
    funext x
    simp
  have hreal : ∀ x z, (respHam' H0 q.1 x z).im = 0 := fun x z => by
    rw [respHam', Matrix.add_apply, Complex.add_im, hH.2 x z, zero_add]
    by_cases h : x = z
    · subst h
      simp
    · simp [diagonal_apply_ne _ h]
  have e := positiveRoot_unique hherm hreal hrem ⟨h2, h3⟩ h1 h4 hν'
  refine ⟨hqd, e, ?_⟩
  rw [e]
  simp only [baseData, conjActiveDil_scale, stateData', stateG', RespData.mk.injEq, and_true]
  field_simp

/-- The conjugated matrix `M` from `T` at the scale of the node itself: `βy ≥ r²/κ` gives
`‖M‖ ≤ κ‖T‖`. -/
private theorem cp_M_of_T (d : RespData l) (hd : RootState d) {φ r : Site l → ℝ} {κ L : ℝ}
    (hr : ∀ x, 0 < r x) (hκ : 0 ≤ κ) (hs : ∀ x, r x ^ 2 ≤ κ * (d.β * d.y x))
    (hT : OpNormLe (conjActiveCol_T d φ) L) : OpNormLe (conjActiveDil_M d φ r) (κ * L) := by
  obtain ⟨hβ, -, H, E, -, hν, -⟩ := id hd
  have hy : ∀ x, 0 < d.y x := hν.2.2
  have hby : ∀ x, 0 < d.β * d.y x := fun x => mul_pos hβ (hy x)
  have hD0 : ∀ x, 0 < conjActiveDil_D d r x := fun x => div_pos (Real.sqrt_pos.2 (hby x)) (hr x)
  have hD : ∀ x, ‖(((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)‖ ≤ Real.sqrt κ := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 (hD0 x)).le]
    refine Real.le_sqrt_of_sq_le ?_
    rw [conjActiveDil_D, inv_div, div_pow, Real.sq_sqrt (hby x).le, div_le_iff₀ (hby x)]
    exact hs x
  have e : conjActiveDil_M d φ r = diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) *
      conjActiveCol_T d φ * diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) := by
    ext a b
    rw [mul_diagonal, diagonal_mul, conjActiveDil_M_apply d hβ hy φ r hr]
  rw [e]
  intro v
  have hstep : ∀ u : Site l → ℂ,
      ∑ x, ‖(((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ) * u x‖ ^ 2 ≤ κ * ∑ x, ‖u x‖ ^ 2 := fun u => by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [norm_mul, mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have := pow_le_pow_left₀ (norm_nonneg _) (hD x) 2
    rwa [Real.sq_sqrt hκ] at this
  have e1 : ∀ x, ((diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ)) *
      conjActiveCol_T d φ * diagonal (fun x => (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ))) *ᵥ v) x =
      (((conjActiveDil_D d r x)⁻¹ : ℝ) : ℂ) * (conjActiveCol_T d φ *ᵥ
        fun z => (((conjActiveDil_D d r z)⁻¹ : ℝ) : ℂ) * v z) x := fun x => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    congr 2
    funext z
    rw [Matrix.mulVec_diagonal]
  simp only [e1]
  refine (hstep _).trans ?_
  have h1 := hT fun z => (((conjActiveDil_D d r z)⁻¹ : ℝ) : ℂ) * v z
  have h2 := hstep v
  calc κ * ∑ x, ‖(conjActiveCol_T d φ *ᵥ fun z => (((conjActiveDil_D d r z)⁻¹ : ℝ) : ℂ) * v z) x‖ ^
      2
      ≤ κ * (L ^ 2 * (κ * ∑ x, ‖v x‖ ^ 2)) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hκ
        exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = (κ * L) ^ 2 * ∑ x, ‖v x‖ ^ 2 := by ring

private theorem cp_M_smul (d : RespData l) (φ r : Site l → ℝ) (c : ℝ) :
    conjActiveDil_M d φ (fun x => c * r x) = ((c ^ 2 : ℝ) : ℂ) • conjActiveDil_M d φ r := by
  ext a b
  simp only [conjActiveDil_M, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- The numbers of a node at time at most `60 log 𝔪`: `γe^{−s} ≥ 𝔪^{−61}`. -/
private theorem cp_rem {𝔪 s : ℝ} (h𝔪 : 0 < 𝔪) (hs : s ≤ 60 * Real.log 𝔪) :
    𝔪 ^ (-(61 : ℝ)) ≤ remVar (1 / 𝔪) s := by
  have h6 : Real.exp (-(60 * Real.log 𝔪)) = 𝔪 ^ (-(60 : ℝ)) := by
    rw [Real.rpow_def_of_pos h𝔪]
    congr 1
    ring
  have h7 : 𝔪 ^ (-(61 : ℝ)) = 1 / 𝔪 * 𝔪 ^ (-(60 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one, ← Real.rpow_add h𝔪]
    norm_num
  rw [h7, remVar, ← h6]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg hs)) (by positivity)

private theorem cp_exp_two : (1 : ℝ) / 8 ≤ Real.exp (-2) := by
  have h : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [Real.exp_neg, ← one_div]
  refine one_div_le_one_div_of_le (Real.exp_pos _) ?_
  rw [h2]
  nlinarith [Real.exp_pos 1]

/-- The node conditions of the trace estimate at a node at time `s'` of the window that starts at
time `s ≤ s' ≤ s + 2` (§14.6): they follow from (14.2) [wa:ordinary] and the row test (14.12)
[wa:decline] at the node, for the weights, scales and masses frozen at `s`, with `κ = 40`. -/
theorem conjActiveProb_node (c₀ C₀ Ab B₀ τ b δ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hτ : 0 < τ) (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E C ζm s₁ s s' σ : ℝ) (Z : Site l → ℝ) (ν : Site l → ℂ)
      (F : Site l → ℝ), RealSym H0 → 0 ≤ C → 0 < ζm → LipOne F → (σ = 1 ∨ σ = -1) →
      s ≤ s' → s' ≤ s + 2 → s' ≤ 60 * Real.log 𝔪 →
      ConjActiveProb_Hyp (baseData H0 E (1 / 𝔪) m.im (Z, s') ν) 𝔪 𝔟 C ζm b δ τ s₁ s' m →
      ν = rootField' H0 E (1 / 𝔪) (Z, s') ∧
      baseData H0 E (1 / 𝔪) m.im (Z, s') ν =
        conjActiveDil_scale (stateData' H0 E (1 / 𝔪) (Z, s')) m.im ∧
      ConjActiveProb_Node H0 E (1 / 𝔪)
        (conjActiveProb_phi 𝔪 𝔟 m.im ζm (conjActiveCol_aac Ab B₀ τ b δ) b s₁ s σ F)
        (fun _ => Real.sqrt (m.im * remVar (1 / 𝔪) s)) (fun _ => m.im ^ 2 * remVar (1 / 𝔪) s) 40
        (𝔟 ^ (-(dExp / 1000))) (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12)))
        (𝔪 ^ (2 * B₀ + 62)) (Z, s') := by
  obtain ⟨M1, hM1, henv⟩ := conjActiveCol_env c₀ C₀ hc₀ hC₀
  obtain ⟨M2, -, hwt⟩ := conjActiveCol_weight Ab B₀ τ b δ hAb hB₀ hτ hb hb1 hδ
  obtain ⟨M3, -, hscal⟩ := conjActiveDil_scalar Ab 1 1 1 1 1 hAb zero_le_one zero_le_one
    zero_le_one one_pos
  obtain ⟨M4, -, hnum⟩ := cp_num 0 (3 * C₀) (8 * C₀ + 4 / c₀)
  refine ⟨max (max M1 M2) (max M3 M4), hM1.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l _ hl m hY hYC hre H0 E C ζm s₁ s s' σ Z ν F hH hC hζm hF hσ hss hs2 hs60 hyp
  have h1 : M1 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_left _ _)).trans h𝔪
  have h2 : M2 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_left _ _)).trans h𝔪
  have h3 : M3 ≤ 𝔪 := ((le_max_left _ _).trans (le_max_right _ _)).trans h𝔪
  have h4 : M4 ≤ 𝔪 := ((le_max_right _ _).trans (le_max_right _ _)).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := hM1.trans h1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hY0 : 0 < m.im := hc₀.trans_le hY
  obtain ⟨-, -, hQ4⟩ := hscal 𝔪 𝔟 h3 h𝔟 h𝔪𝔟
  obtain ⟨-, hn1, hn2⟩ := hnum 𝔪 h4
  obtain ⟨hroot, ⟨d₀, cr, s'', A, B, CP, Δ, hΔ, hO⟩, hrow⟩ := hyp
  set d := baseData H0 E (1 / 𝔪) m.im (Z, s') ν with hd
  have hQ : OpNormLe (analyticQ d.G d.β) (1 / 4) :=
    cp_op_mono hQ4 (Real.rpow_nonneg h𝔟.le _) hO.2.2.2.1
  obtain ⟨hdom, hν, hsc, -⟩ := conjActiveDil_baseData hH hγ hY0 hroot hQ
  refine ⟨hν, hsc, hdom, ?_, ?_⟩
  · -- the field cap
    intro x
    have hy := cp_field hY0 hΔ hO.1 x
    have e1 : (stateData' H0 E (1 / 𝔪) (Z, s')).ν x = ν x := by rw [hν]; rfl
    have e2 : d.y x = (ν x).im / m.im := Complex.div_ofReal_im _ _
    have h5 : m.im / 2 ≤ (ν x).im := by
      rw [e2, le_div_iff₀ hY0] at hy
      linarith [hy.1]
    have h6 : ‖ν x - m‖ ≤ m.im / 2 := by
      have h7 := (hO.1 x).trans hΔ
      have e3 : d.ν x - m / (m.im : ℂ) = (ν x - m) / (m.im : ℂ) := by
        rw [sub_div]; rfl
      rw [e3, norm_div, Complex.norm_real, Real.norm_of_nonneg hY0.le, div_le_iff₀ hY0] at h7
      linarith
    have h7 : ‖ν x‖ ≤ C₀ + 3 / 2 * (C₀ * (2 + Real.log 𝔪)) := by
      have h8 : ‖m‖ ≤ |m.re| + |m.im| := Complex.norm_le_abs_re_add_abs_im m
      rw [abs_of_pos hY0] at h8
      have h9 : ‖ν x‖ ≤ ‖ν x - m‖ + ‖m‖ := by simpa using norm_add_le (ν x - m) m
      linarith
    have h8 : 1 / (ν x).im ≤ 2 / c₀ := by
      rw [div_le_div_iff₀ (by linarith) hc₀]
      linarith
    have h9 : 𝔪 ≤ 𝔪 ^ (2 * B₀ + 62) := by
      have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 : ℝ) ≤ 2 * B₀ + 62 by linarith)
      rwa [Real.rpow_one] at this
    change ‖(stateData' H0 E (1 / 𝔪) (Z, s')).ν x‖ + 1 / ((stateData' H0 E (1 / 𝔪) (Z, s')).ν
        x).im ≤ _
    rw [e1]
    have h10 : 2 / c₀ = 4 / c₀ / 2 := by ring
    linarith
  · -- the gate
    have hs0 : 0 < remVar (1 / 𝔪) s := mul_pos hγ (Real.exp_pos _)
    have hst := henv 𝔪 𝔟 B₀ s' m h1 hY hYC hs60 l d d₀ cr s'' (Real.log 𝔪) A B CP C Δ hl hroot rfl
      rfl hO hΔ
    have hcmp : zetaRamp ζm s₁ s * Real.sqrt (conjActiveProb_ref l 𝔪 m.im s).h /
        capLen 𝔟 (dExp * Real.log 𝔟) s ≤ Real.exp 1 * (zetaRamp ζm s₁ s' * Real.sqrt d.h /
          capLen 𝔟 (dExp * Real.log 𝔟) s') :=
      conjActiveCol_frozen (conjActiveProb_ref l 𝔪 m.im s) d hζm h𝔟 hss hs2
        (conjActiveCol_h rfl rfl rfl rfl)
    obtain ⟨hz, -, -, hR, -⟩ := conjActiveCol_ramp (s₀ := dExp * Real.log 𝔟) (s₁ := s₁) hζm h𝔟
      (le_refl s)
    obtain ⟨hz', -, -, hR', -⟩ := conjActiveCol_ramp (s₀ := dExp * Real.log 𝔟) (s₁ := s₁) hζm h𝔟
      (le_refl s')
    have hB : ∀ σ' : ℝ, σ' = 1 ∨ σ' = -1 → ConjActiveCol_Bound d.mass d.m 2
        (1 / 2 * (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 1000)))) (conjActiveCol_T d
          (conjActiveProb_phi 𝔪 𝔟 m.im ζm (conjActiveCol_aac Ab B₀ τ b δ) b s₁ s σ' F)) :=
      fun σ' hσ' => hwt 𝔪 𝔟 h2 h𝔟 h𝔪𝔟 l (conjActiveProb_ref l 𝔪 m.im s) d _ _ _ _ hst hz
        (by linarith) hz' (by linarith) hcmp hrow _ (conjActiveCol_aac_pos hAb hB₀ hτ hδ).1.le
            le_rfl
        F hF σ' hσ'
    have hneg : (fun x => -conjActiveProb_phi 𝔪 𝔟 m.im ζm (conjActiveCol_aac Ab B₀ τ b δ) b s₁ s σ F
        x) = conjActiveProb_phi 𝔪 𝔟 m.im ζm (conjActiveCol_aac Ab B₀ τ b δ) b s₁ s (-σ) F := by
      funext x
      simp only [conjActiveProb_phi, conjActiveCol_phi]
      ring
    have hrat : 1 / 8 * remVar (1 / 𝔪) s ≤ remVar (1 / 𝔪) s' ∧
        remVar (1 / 𝔪) s' ≤ remVar (1 / 𝔪) s := by
      have e1 : remVar (1 / 𝔪) s' = Real.exp (-(s' - s)) * remVar (1 / 𝔪) s := by
        rw [remVar, remVar, mul_left_comm, ← Real.exp_add]
        ring_nf
      rw [e1]
      refine ⟨mul_le_mul_of_nonneg_right (cp_exp_two.trans (Real.exp_le_exp.2 (by linarith)))
          hs0.le,
        ?_⟩
      exact mul_le_of_le_one_left hs0.le (Real.exp_le_one_iff.2 (by linarith))
    have hβ : d.β = m.im ^ 2 * remVar (1 / 𝔪) s' := rfl
    have hY2 : 0 < m.im ^ 2 := by positivity
    have hr1 := mul_le_mul_of_nonneg_left hrat.1 hY2.le
    have hr2 := mul_le_mul_of_nonneg_left hrat.2 hY2.le
    have hw0 : 0 < m.im ^ 2 * remVar (1 / 𝔪) s := by positivity
    rw [← hβ] at hr1 hr2
    have hβ0 : 0 < d.β := hroot.1
    have hRR : ∀ _ : Site l, (Real.sqrt m.im * Real.sqrt (m.im * remVar (1 / 𝔪) s)) ^ 2 =
        m.im ^ 2 * remVar (1 / 𝔪) s := fun _ => by
      rw [mul_pow, Real.sq_sqrt hY0.le, Real.sq_sqrt (by positivity)]
      ring
    refine (conjActiveDil_gate_scale _ hY0 _ _ _ _ _ _ _).1 ?_
    rw [← hsc]
    refine conjActiveDil_gate_of d d₀ _ _ _ hroot h𝔟 hC (Real.log_nonneg h𝔪1) hQ4 hO (fun x => ?_)
      (fun x => ?_) (hB σ hσ) (by
        rw [hneg]
        exact hB (-σ) (by rcases hσ with rfl | rfl <;> simp))
    · have hy := cp_field hY0 hΔ hO.1 x
      rw [hRR x]
      have h7 := mul_le_mul_of_nonneg_left hy.1 hβ0.le
      have h8 := mul_le_mul_of_nonneg_left hy.2 hβ0.le
      constructor <;> linarith
    · have hy := cp_field hY0 hΔ hO.1 x
      have hm : d.m * d.mass x = d.β * d.y x ^ 2 := by
        rw [RespData.mass, RespData.h]
        field_simp [hroot.2.1.ne']
      have hy1 : 1 / 4 ≤ d.y x ^ 2 := by nlinarith
      have hy2 : d.y x ^ 2 ≤ 9 / 4 := by nlinarith
      rw [hm]
      have h7 := mul_le_mul_of_nonneg_left hy1 hβ0.le
      have h8 := mul_le_mul_of_nonneg_left hy2 hβ0.le
      constructor <;> linarith

/-- The Hilbert caps of (14.14) [wa:trace] along a stage `[k_a, k_b]` (§14.6). Let the tests of the
trace estimate hold on the windows of the stage with `L = 2L_s`, where `L₁ = 16L_se^{2H_*}` and
`L₁^{e^{−3b/16}} ≤ L_s/2`, and let the cap at the start of the stage be `L_s`. If (14.2)
[wa:ordinary] and the row test hold at the nodes before `i`, the steps are small, and the state at
`i` is a root state with field at most `3/2`, then the cap at `i` is `L₁`, and it is `L_s/2` from
time `19/8` after the start on. -/
theorem conjActiveProb_path (c₀ C₀ Ab B₀ τ b δ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hAb : 1 ≤ Ab)
    (hB₀ : 0 ≤ B₀) (hτ : 0 < τ) (hb : 0 < b) (hb1 : b ≤ 1) (hδ : 0 < δ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) →
    ∀ (m : ℂ), c₀ ≤ m.im → m.im ≤ C₀ * (2 + Real.log 𝔪) → |m.re| ≤ C₀ →
    ∀ (H0 : Matrix (Site l) (Site l) ℂ) (E C ζm L₀ Hs L₁ Ls : ℝ) (n Nw : ℕ) (g : GridNodes n)
      (X : ℕ → Site l → ℝ) (ν : ℕ → Site l → ℂ) (ka kb : ℕ) (Fam : Finset (Site l → ℝ)),
      RealSym H0 → 0 ≤ C → 0 < ζm → (∀ F ∈ Fam, LipOne F) → 0 ≤ Hs → 16 ≤ Ls →
      16 * Ls * Real.exp (2 * Hs) = L₁ → L₁ ^ Real.exp (-(3 * b / 16)) ≤ Ls / 2 →
      ka ≤ kb → g.mesh ≤ 1 / 8 → gridTime g kb ≤ 60 * Real.log 𝔪 →
      gridTime g kb - gridTime g ka ≤ 2 * L₀ → 16 / 5 * L₀ < Nw →
      (∀ e < Nw, ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
        let q := conjActiveProb_start g ka kb e
        ConjActiveProb_Win H0 E (1 / 𝔪) g X q kb
          (conjActiveProb_phi 𝔪 𝔟 m.im ζm (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
            (gridTime g q) σ F)
          (fun _ => Real.sqrt (m.im * remVar (1 / 𝔪) (gridTime g q)))
          (fun _ => m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q)) 40 (𝔟 ^ (-(dExp / 1000)))
          (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62))
          (2 * Ls) Hs) →
      let d : ℕ → RespData l := fun i => baseData H0 E (1 / 𝔪) m.im (X i, gridTime g i) (ν i)
      ConjActiveProb_Cap (d ka) Fam 𝔟 ζm (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
        (gridTime g ka) Ls →
      ∀ i, ka ≤ i → i ≤ kb →
        (∀ i', ka ≤ i' → i' < i →
          ConjActiveProb_Hyp (d i') 𝔪 𝔟 C ζm b δ τ (gridTime g ka) (gridTime g i') m ∧
          ‖X (i' + 1) - X i'‖ + |gridTime g (i' + 1) - gridTime g i'| ≤
            (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ)) →
        RootState (d i) → (∀ x, (d i).y x ≤ 3 / 2) →
        ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
          (gridTime g i) L₁ ∧
        (gridTime g ka + 19 / 8 ≤ gridTime g i →
          ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
            (gridTime g i) (Ls / 2)) := by
  obtain ⟨M1, hM1, hnode⟩ := conjActiveProb_node c₀ C₀ Ab B₀ τ b δ hc₀ hC₀ hAb hB₀ hτ hb hb1 hδ
  obtain ⟨Vn, -, hnext⟩ := conjActiveProb_next
  refine ⟨max M1 Vn, hM1.trans (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔪𝔟 l _ hl m hY hYC hre H0 E C ζm L₀ Hs L₁ Ls n Nw g X ν ka kb Fam hH hC hζm hFam
    hHs hLs hL hL2 hab hmesh hs60 hlen hNw htest d hcap0
  have h1 : M1 ≤ 𝔪 := (le_max_left _ _).trans h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := hM1.trans h1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : 0 < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
  have hY0 : 0 < m.im := hc₀.trans_le hY
  have hmono : ∀ {i j : ℕ}, i ≤ j → gridTime g i ≤ gridTime g j := fun h => stb_time_mono g h
  set V := 𝔪 ^ (2 * B₀ + 62) with hV
  have hVm : 𝔪 ≤ V := by
    have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (show (1 : ℝ) ≤ 2 * B₀ + 62 by linarith)
    rwa [Real.rpow_one] at this
  have hlV : (l : ℝ) ^ 2 ≤ V := by
    have h2 : (𝔪 ^ (B₀ + 1)) ^ 2 = 𝔪 ^ (2 * B₀ + 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
      push_cast
      ring_nf
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2).trans ?_
    rw [h2]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have hβV : ∀ i ≤ kb, (remVar (1 / 𝔪) (gridTime g i))⁻¹ ≤ V := fun i hi => by
    have h2 := cp_rem h𝔪0 ((hmono hi).trans hs60)
    refine (inv_anti₀ (Real.rpow_pos_of_pos h𝔪0 _) h2).trans ?_
    rw [← Real.rpow_neg h𝔪0.le]
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by linarith)
  have hLsL : Ls ≤ L₁ := by
    have h2 : 1 ≤ Real.exp (2 * Hs) := Real.one_le_exp (by positivity)
    rw [← hL]
    nlinarith
  have hLs0 : 0 ≤ Ls := by linarith
  -- one window
  have hwin : ∀ e < Nw, ∀ i, conjActiveProb_start g ka kb e ≤ i → i ≤ kb →
      gridTime g i - gridTime g (conjActiveProb_start g ka kb e) ≤ 2 →
      (∀ i', ka ≤ i' → i' < i →
        ConjActiveProb_Hyp (d i') 𝔪 𝔟 C ζm b δ τ (gridTime g ka) (gridTime g i') m ∧
        ‖X (i' + 1) - X i'‖ + |gridTime g (i' + 1) - gridTime g i'| ≤ V ^ (-37 : ℝ)) →
      RootState (d i) → (∀ x, (d i).y x ≤ 3 / 2) →
      ConjActiveProb_Cap (d (conjActiveProb_start g ka kb e)) Fam 𝔟 ζm
        (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
        (gridTime g (conjActiveProb_start g ka kb e)) Ls →
      ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
        (gridTime g i) L₁ ∧
      (gridTime g (conjActiveProb_start g ka kb e) + 1 ≤ gridTime g i →
        ConjActiveProb_Cap (d i) Fam 𝔟 ζm (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
          (gridTime g i) (Ls / 2)) := by
    intro e he i hqi hib hs2 hhyp hroot hy hcap
    have hq1 := (conjActiveProb_start_spec g hab e).1
    have ht := htest e he
    set q := conjActiveProb_start g ka kb e with hq
    rcases hqi.eq_or_lt with h2 | h2
    · rw [← h2]
      exact ⟨fun F hF σ hσ => cp_op_mono hLsL hLs0 (hcap F hF σ hσ), fun h => by linarith⟩
    have hgate : ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → ∀ i', q ≤ i' → i' < i → _ :=
      fun F hF σ hσ i' h3 h4 => hnode 𝔪 𝔟 h1 h𝔟 h𝔪𝔟 l hl m hY hYC hre H0 E C ζm (gridTime g ka)
        (gridTime g q) (gridTime g i') σ (X i') (ν i') F hH hC hζm (hFam F hF) hσ (hmono h3)
        (by linarith [hmono h4.le]) ((hmono (h4.le.trans hib)).trans hs60)
        (hhyp i' (hq1.trans h3) h4).1
    have hs0 : 0 < remVar (1 / 𝔪) (gridTime g q) := mul_pos hγ (Real.exp_pos _)
    set r0 : Site l → ℝ := fun _ => Real.sqrt (m.im * remVar (1 / 𝔪) (gridTime g q)) with hr0
    have hr0p : ∀ x, 0 < r0 x := fun _ => Real.sqrt_pos.2 (by positivity)
    have hRR : ∀ x, (Real.sqrt m.im * r0 x) ^ 2 = m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) :=
      fun _ => by
        rw [mul_pow, Real.sq_sqrt hY0.le, Real.sq_sqrt (by positivity)]
        ring
    have key : ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 → _ := fun F hF σ hσ => by
      have hq0 := hgate F hF σ hσ q le_rfl h2
      have hlast := hgate F hF σ hσ (i - 1) (by omega) (by omega)
      have hstep := (hhyp (i - 1) (by omega) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at hstep
      -- the start
      have hMq : OpNormLe (conjActiveDil_M (stateData' H0 E (1 / 𝔪) (X q, gridTime g q))
          (conjActiveProb_phi 𝔪 𝔟 m.im ζm (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
            (gridTime g q) σ F) r0) (2 * Ls) := by
        rw [← conjActiveDil_scale_M _ hY0, ← hq0.2.1]
        have hhq := (hhyp q hq1 h2).1
        obtain ⟨d₀, cr, s'', A, B, CP, Δ, hΔ, hO⟩ := hhq.ord
        refine cp_M_of_T (d q) hhq.root (fun x => mul_pos (Real.sqrt_pos.2 hY0) (hr0p x)) two_pos.le
          (fun x => ?_) (hcap F hF σ hσ)
        have h3 := (cp_field hY0 hΔ hO.1 x).1
        have h4 : 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) := by positivity
        rw [hRR x]
        change _ ≤ 2 * (m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) * (d q).y x)
        have h5 := mul_le_mul_of_nonneg_left h3 h4.le
        linarith
      have hMi := ht F hF σ hσ hMq i h2.le hib hs2 fun i' h3 h4 => (hgate F hF σ hσ i' h3 h4).2.2
      -- the state at the node
      obtain ⟨-, -, hbase⟩ := hnext l H0 E (1 / 𝔪) m.im V (X (i - 1), gridTime g (i - 1))
        (X i, gridTime g i) (ν i) hH hγ hγ1 hY0 (((le_max_right _ _).trans h𝔪).trans hVm) hlV
        (stb_time_nonneg g _) (stb_time_nonneg g _) (hβV _ (by omega)) hlast.2.2.dom
            hlast.2.2.gate.gap
        hlast.2.2.cap hstep hroot
      rw [← conjActiveDil_scale_M _ hY0, ← hbase] at hMi
      have hc2 : Real.sqrt (2 / 5) ^ 2 = 2 / 5 := Real.sq_sqrt (by norm_num)
      have hMr : OpNormLe (conjActiveDil_M (d i) (conjActiveCol_phi (d q)
          (conjActiveCol_aac Ab B₀ τ b δ) (zetaRamp ζm (gridTime g ka) (gridTime g q)) b
          (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g q)) σ F)
          (fun x => Real.sqrt (2 / 5) * (Real.sqrt m.im * r0 x)))
          (4 * Ls * Real.exp (Hs * (gridTime g i - gridTime g q))) := by
        rw [cp_M_smul, hc2]
        intro v
        have h3 := hMi v
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow,
          ← Finset.mul_sum]
        have e1 : ‖(((2 / 5 : ℝ)) : ℂ)‖ = 2 / 5 := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        rw [e1]
        refine (mul_le_mul_of_nonneg_left h3 (by norm_num)).trans (le_of_eq ?_)
        ring
      have hrat : remVar (1 / 𝔪) (gridTime g i) ≤ remVar (1 / 𝔪) (gridTime g q) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg (hmono h2.le))) hγ.le
      exact conjActiveStart_window (d q) (d i) hroot
        (div_pos (by change 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q); positivity)
          (by change 0 < 1 / (1 / 𝔪 * m.im); positivity)) (hFam F hF) hζm h𝔟 hb
        (hmono h2.le) (by linarith) (conjActiveCol_h rfl rfl rfl rfl)
        (fun x => mul_pos (Real.sqrt_pos.2 (by norm_num)) (mul_pos (Real.sqrt_pos.2 hY0) (hr0p x)))
        (show (1 : ℝ) ≤ 4 by norm_num) hHs (fun x => by
          rw [mul_pow, hc2, hRR x]
          have h3 : 0 < m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) := by positivity
          have h4 : (d i).β ≤ m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q) :=
            mul_le_mul_of_nonneg_left hrat (by positivity)
          have h5 : (d i).β * (d i).y x ≤ (d i).β * (3 / 2) :=
            mul_le_mul_of_nonneg_left (hy x) hroot.1.le
          linarith) hLs (by rw [← hL]; ring) hL2 hMr
    exact ⟨fun F hF σ hσ => (key F hF σ hσ).2.1, fun h F hF σ hσ => (key F hF σ hσ).2.2 h⟩
  -- the starts with cap `L_s`
  intro i hai hib hhyp hroot hy
  have hstate : ∀ i', ka ≤ i' → i' ≤ i → RootState (d i') ∧ ∀ x, (d i').y x ≤ 3 / 2 := by
    intro i' h2 h3
    rcases h3.eq_or_lt with rfl | h3
    · exact ⟨hroot, hy⟩
    · obtain ⟨h4, ⟨d₀, cr, s'', A, B, CP, Δ, hΔ, hO⟩, -⟩ := (hhyp i' h2 h3).1
      exact ⟨h4, fun x => (cp_field hY0 hΔ hO.1 x).2⟩
  have hti : gridTime g i - gridTime g ka ≤ 2 * L₀ := by linarith [hmono hib]
  have hstart0 : conjActiveProb_start g ka kb 0 = ka :=
    le_antisymm ((conjActiveProb_start_spec g hab 0).2.2.1 ka le_rfl (by simp))
      (conjActiveProb_start_spec g hab 0).1
  have heN : ∀ e : ℕ, gridTime g ka + 5 / 8 * e ≤ gridTime g i → e < Nw := fun e he => by
    have : (e : ℝ) < Nw := by linarith
    exact_mod_cast this
  have hgood : ∀ e : ℕ, e ≠ 1 → gridTime g ka + 5 / 8 * e ≤ gridTime g i →
      gridTime g ka + 5 / 8 * e ≤ gridTime g (conjActiveProb_start g ka kb e) →
      ConjActiveProb_Cap (d (conjActiveProb_start g ka kb e)) Fam 𝔟 ζm
        (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
        (gridTime g (conjActiveProb_start g ka kb e)) Ls := by
    intro e
    induction e using Nat.strong_induction_on with
    | _ e ih =>
    intro he1 hei hes
    rcases Nat.eq_zero_or_pos e with rfl | he0
    · rw [hstart0]
      exact hcap0
    obtain ⟨e', he'1, he'e, hd1, hd2⟩ : ∃ e' : ℕ, e' ≠ 1 ∧ e' < e ∧ (e : ℝ) - e' ≤ 3 ∧
        2 ≤ (e : ℝ) - e' := by
      by_cases h3 : e = 3
      · exact ⟨0, by omega, by omega, by rw [h3]; norm_num, by rw [h3]; norm_num⟩
      · refine ⟨e - 2, by omega, by omega, ?_, ?_⟩ <;>
          rw [Nat.cast_sub (by omega)] <;> push_cast <;> linarith
    obtain ⟨hp1, hp2, hp3, hp4, hp5⟩ := conjActiveProb_start_spec g hab e'
    obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := conjActiveProb_start_spec g hab e
    set q := conjActiveProb_start g ka kb e with hq
    have hpq : conjActiveProb_start g ka kb e' ≤ q := hp3 q hq1 (by linarith)
    have hqi : q ≤ i := hq3 i hai hei
    have hpt : gridTime g ka + 5 / 8 * e' ≤ gridTime g (conjActiveProb_start g ka kb e') := by
      rcases hp2.eq_or_lt with h3 | h3
      · have h4 : q = kb := le_antisymm hq2 (h3 ▸ hpq)
        rw [h3, ← h4]
        linarith
      · exact hp4 h3
    have hc := ih e' he'e he'1 (by linarith) hpt
    obtain ⟨hr1, hr2⟩ := hstate q hq1 hqi
    have hw := (hwin e' (heN e' (by linarith)) q hpq hq2 (by linarith)
      (fun i' h3 h4 => hhyp i' h3 (by omega)) hr1 hr2 hc).2 (by linarith)
    exact fun F hF σ hσ => cp_op_mono (by linarith) (by linarith) (hw F hF σ hσ)
  -- the choice of the window of a node
  have hpick : ∀ e : ℕ, e ≠ 1 → gridTime g ka + 5 / 8 * e ≤ gridTime g i →
      conjActiveProb_start g ka kb e ≤ i ∧
      gridTime g ka + 5 / 8 * e ≤ gridTime g (conjActiveProb_start g ka kb e) ∧
      gridTime g (conjActiveProb_start g ka kb e) ≤ gridTime g ka + 5 / 8 * e + 1 / 8 ∧
      ConjActiveProb_Cap (d (conjActiveProb_start g ka kb e)) Fam 𝔟 ζm
        (conjActiveCol_aac Ab B₀ τ b δ) b (gridTime g ka)
        (gridTime g (conjActiveProb_start g ka kb e)) Ls := by
    intro e he1 hei
    obtain ⟨hq1, hq2, hq3, hq4, hq5⟩ := conjActiveProb_start_spec g hab e
    have h3 := hq3 i hai hei
    have h4 : gridTime g ka + 5 / 8 * e ≤ gridTime g (conjActiveProb_start g ka kb e) := by
      rcases hq2.eq_or_lt with h4 | h4
      · have h5 : i = kb := le_antisymm hib (h4 ▸ h3)
        rw [h4, ← h5]
        exact hei
      · exact hq4 h4
    exact ⟨h3, h4, by linarith, hgood e he1 hei h4⟩
  constructor
  · by_cases h2 : gridTime g i - gridTime g ka ≤ 2
    · have h3 := hpick 0 (by omega) (by simpa using hmono hai)
      have h4 := hwin 0 (heN 0 (by simpa using hmono hai)) i h3.1 hib (by rw [hstart0]; exact h2)
        hhyp hroot hy h3.2.2.2
      exact h4.1
    · set t := gridTime g i - gridTime g ka with ht
      have h3 := Nat.floor_le (show 0 ≤ (t - 1 / 8) * (8 / 5) by linarith)
      have h4 := Nat.lt_floor_add_one ((t - 1 / 8) * (8 / 5))
      set e := ⌊(t - 1 / 8) * (8 / 5)⌋₊ with he
      have h5 : e ≠ 1 := fun h => by
        rw [h] at h4
        norm_num at h4
        linarith
      have h6 := hpick e h5 (by linarith)
      exact (hwin e (heN e (by linarith)) i h6.1 hib (by linarith) hhyp hroot hy h6.2.2.2).1
  · intro h2
    set t := gridTime g i - gridTime g ka with ht
    have h3 := Nat.floor_le (show 0 ≤ (t - 9 / 8) * (8 / 5) by linarith)
    have h4 := Nat.lt_floor_add_one ((t - 9 / 8) * (8 / 5))
    set e := ⌊(t - 9 / 8) * (8 / 5)⌋₊ with he
    have h5 : e ≠ 1 := fun h => by
      rw [h] at h4
      norm_num at h4
      linarith
    have h6 := hpick e h5 (by linarith)
    exact (hwin e (heN e (by linarith)) i h6.1 hib (by linarith) hhyp hroot hy h6.2.2.2).2
      (by linarith)

/-- A point of the tests of stage `j` satisfies the window statements for the base matrix and the
path of the process (§14.6), as in the hypothesis of `conjActiveProb_path`. -/
theorem conjActiveProb_test_win {n : ℕ} {Ωs : Fin (n + 1) → Type}
    {E 𝔪 𝔟 B₀ ζm a b C L Hs : ℝ} {Nw : ℕ} {m : ℂ} {g : GridNodes n} {k : ℕ → ℕ}
    {Fam : Finset (Site l → ℝ)} {ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ}
    {j : ℕ} {ω : GridSpace (Site l) n Ωs}
    (h : ω ∈ conjActiveProb_test E 𝔪 𝔟 B₀ ζm a b C L Hs Nw m g k Fam ℰ j) :
    ∀ e < Nw, ∀ F ∈ Fam, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      let q := conjActiveProb_start g (k j) (k (j + 1)) e
      ConjActiveProb_Win (stageBaseE m.im ℰ ω (j + 1)) E (1 / 𝔪) g
        (fun i => gridX g (1 / 𝔪) i ω) q (k (j + 1))
        (conjActiveProb_phi 𝔪 𝔟 m.im ζm a b (gridTime g (k j)) (gridTime g q) σ F)
        (fun _ => Real.sqrt (m.im * remVar (1 / 𝔪) (gridTime g q)))
        (fun _ => m.im ^ 2 * remVar (1 / 𝔪) (gridTime g q)) 40 (𝔟 ^ (-(dExp / 1000)))
        (C * (1 + Real.log 𝔪) * 𝔟 ^ (-(dExp / 24))) (𝔟 ^ (-(dExp / 12))) (𝔪 ^ (2 * B₀ + 62)) L Hs :=
  h

/-- The size of one step of the grid: with draws at most `v^{−1/12}` and a mesh below a fixed power
of `ℓ²`, the step of the potential and of the time is below the power of `𝔪` in
`conjActiveProb_path`. -/
theorem conjActiveProb_step (B₀ : ℝ) (hB₀ : 0 ≤ B₀) :
    ∃ Ag₀ : ℝ, 0 ≤ Ag₀ ∧ ∀ 𝔪 : ℝ, 2 ≤ 𝔪 → ∀ (l : ℕ) [NeZero l], 𝔪 ≤ (l : ℝ) ^ 2 →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) (g : GridNodes n) (Ag : ℝ), Ag₀ ≤ Ag →
      g.MeshCond ((l : ℝ) ^ 2) Ag → ∀ (ω : GridSpace (Site l) n Ωs) (i : ℕ),
      (∀ y, |drawAt ω i y| ≤ g.stepVarN (1 / 𝔪) i ^ (-(1 / 12 : ℝ))) →
      ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ +
        |gridTime g (i + 1) - gridTime g i| ≤ (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) := by
  refine ⟨12 / 5 * (37 * (2 * B₀ + 62) + 1), by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl n Ωs g Ag hAg hmesh ω i hdraw
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  set A := 12 / 5 * (37 * (2 * B₀ + 62) + 1) with hA
  have hA0 : 0 ≤ A := by positivity
  have hm0 : 0 ≤ g.mesh := by
    have h1 := stb_step_le_mesh g 0
    have h2 := stb_time_mono g (Nat.zero_le 1)
    linarith
  have hm : g.mesh ≤ 𝔪 ^ (-A) := by
    refine hmesh.trans ?_
    calc ((l : ℝ) ^ 2) ^ (-Ag) ≤ ((l : ℝ) ^ 2) ^ (-A) :=
          Real.rpow_le_rpow_of_exponent_le (h𝔪1.trans hl) (by linarith)
      _ ≤ 𝔪 ^ (-A) := Real.rpow_le_rpow_of_nonpos h𝔪0 hl (by linarith)
  have hm1 : g.mesh ≤ 1 := hm.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by linarith))
  set M := g.mesh ^ (5 / 12 : ℝ) with hM
  have hM0 : 0 ≤ M := Real.rpow_nonneg hm0 _
  have hv := stb_stepVar g (show 0 ≤ 1 / 𝔪 by positivity) i
  have hvm : g.stepVarN (1 / 𝔪) i ≤ g.mesh := by
    refine (stb_stepVar_mesh g (by positivity) i).trans (mul_le_of_le_one_left hm0 ?_)
    rw [div_le_one h𝔪0]
    exact h𝔪1
  have h1 : ‖gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω‖ ≤ M := by
    refine (pi_norm_le_iff_of_nonneg hM0).2 fun y => ?_
    rw [Pi.sub_apply, cp_gridX_succ, add_sub_cancel_left, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rcases hv.1.eq_or_lt with h0 | h0
    · rw [← h0, Real.sqrt_zero, zero_mul]
      exact hM0
    · refine (mul_le_mul_of_nonneg_left (hdraw y) (Real.sqrt_nonneg _)).trans ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add h0]
      rw [show (1 : ℝ) / 2 + -(1 / 12) = 5 / 12 by norm_num]
      exact Real.rpow_le_rpow h0.le hvm (by norm_num)
  have h2 : |gridTime g (i + 1) - gridTime g i| ≤ M := by
    rw [abs_of_nonneg (sub_nonneg.2 (stb_time_mono g (Nat.le_succ i)))]
    refine (stb_step_le_mesh g i).trans ?_
    have := Real.rpow_le_rpow_of_exponent_ge' hm0 hm1 (by norm_num)
        (show (5 / 12 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h3 : M ≤ 𝔪 ^ (-(37 * (2 * B₀ + 62) + 1)) := by
    refine (Real.rpow_le_rpow hm0 hm (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_mul h𝔪0.le]
    congr 1
    rw [hA]
    ring
  have h4 : (𝔪 ^ (2 * B₀ + 62)) ^ (-37 : ℝ) = 𝔪 ^ (-(37 * (2 * B₀ + 62) + 1)) * 𝔪 := by
    rw [← Real.rpow_mul h𝔪0.le]
    nth_rewrite 3 [← Real.rpow_one 𝔪]
    rw [← Real.rpow_add h𝔪0]
    congr 1
    ring
  have h5 : 0 ≤ 𝔪 ^ (-(37 * (2 * B₀ + 62) + 1)) := Real.rpow_nonneg h𝔪0.le _
  rw [h4]
  nlinarith

end Anderson2D.Stage
