module

public import Anderson2D.Evol.LateBarrier

/-!
# The steps of (13.3) and (13.4) of §13.9 after `s₁`

The facts at a node, the last node `k₁` with `s ≤ s₁ = 3 log Y`, the left Riemann sums of the
late envelope `b₊` of (13.4), the late barrier against the early bound `ε ≤ C e^{−s}/Y²`, and the
induction of §13.9: off the failure events every node lies before the stop `τ₃` and has
`J₀ ≤ B₃/2`.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Warm Anderson2D.Free
open Anderson2D.Fourier

noncomputable section

namespace Anderson2D.Evol

variable {l : ℕ} [NeZero l]

/-! ### Facts at a node -/

/-- Scaling a nonnegative form. -/
theorem lateSteps_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hst h

/-- The reference form `𝓛̄_s = 𝒰_s^{-1}` of (13.1) [cl:reference] is nonnegative. -/
theorem lateSteps_refL_nonneg {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ}
    (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {s : ℝ}
    (hs : 0 ≤ s) :
    LoewnerLe 0 (refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) s) := by
  obtain ⟨h1, h2, h3, h4⟩ := refU_facts 𝔪 h𝔪 l E m cg Cg hcg hm hgap s hs
  obtain ⟨S, W, -, hWT, -, hWW, -⟩ := offConst_sqrt h1 h2 h3 h4
  intro f
  rw [refL, ← hWW, Matrix.zero_mulVec, dotProduct_zero, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hWT]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

/-- `‖M‖ ≤ s` gives `‖M‖ ≤ t` for `0 ≤ s ≤ t`. -/
theorem lateSteps_opNormLe_mono {M : Matrix (Site l) (Site l) ℂ} {s t : ℝ} (h : OpNormLe M s)
    (hs : 0 ≤ s) (hst : s ≤ t) : OpNormLe M t := fun x =>
  (h x).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs hst 2)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- The free root is a positive root of (4.2) at the state `(0, 0)`. -/
private theorem ls_root0 (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
    IsPositiveRoot (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) := by
  obtain ⟨hz, hroot⟩ := hm
  set z : ℂ := E + γ * m with hzdef
  have hpen : fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m) =
      hopping l - z • (1 : Matrix (Site l) (Site l) ℂ) := by
    simp only [fieldPencil, respHam, remVar, neg_zero, Real.exp_zero, mul_one]
    ext a b
    by_cases h : a = b
    · subst h
      simp [hzdef]
      ring
    · simp [h]
  have hK := hopping_sub_smul_mul_freeKernel (L := l) z hz.ne'
  have hinv : (fieldPencil (respHam (0 : Site l → ℝ)) E (remVar γ 0) (fun _ => m))⁻¹ =
      freeKernel l z := by
    rw [hpen]
    exact Matrix.inv_eq_right_inv hK
  refine ⟨?_, fun x => ?_, fun x => ?_⟩
  · rw [hpen]
    exact Matrix.isUnit_det_of_right_inverse hK
  · rw [hinv, freeKernel_diag]
    exact hroot
  · have h1 : z.im = γ * m.im := by simp [hzdef]
    rw [h1] at hz
    exact pos_of_mul_pos_right hz hγ.le

/-- A continuation step from a positive root at the same state returns that root. -/
private theorem ls_contStep_self {E γ ρ : ℝ} (hρ : 0 ≤ ρ) {p : (Site l → ℝ) × ℝ}
    {ν₀ ν : Site l → ℂ} (h0 : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (h : contStep E γ ρ p ν₀ = some ν) : ν = ν₀ := by
  unfold contStep at h
  split_ifs at h with hu
  have e := Option.some.inj h
  rw [← e]
  exact hu.unique hu.exists.choose_spec ⟨h0, fun x => by simp [hρ]⟩

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*}

omit [NeZero l] in
/-- The node `0` of the grid is the state `(0, 0)`. -/
theorem lateSteps_node0 (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) :
    gridX g γ 0 ω = 0 ∧ gridTime g 0 = 0 := by
  refine ⟨funext fun x => by simp [gridX], ?_⟩
  simp only [gridTime]
  rw [← g.time_zero]
  congr 1

/-- The continued positive solution at node `0` is the free root once it exists. -/
theorem lateSteps_path0 (E γ ρ : ℝ) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (m : ℂ)
    (hm : FreeRoot l E γ m) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (h : (rootPath E γ ρ m g ω 0).isSome) : (rootPath E γ ρ m g ω 0).getD 0 = fun _ => m := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h
  rw [hν, Option.getD_some]
  obtain ⟨h1, h2⟩ := lateSteps_node0 g γ ω
  have hr : IsPositiveRoot (respHam (gridX g γ 0 ω, gridTime g 0).1) E
      (remVar γ (gridX g γ 0 ω, gridTime g 0).2) (fun _ => m) := by
    simp only [h1, h2]
    exact ls_root0 E γ hγ m hm
  exact ls_contStep_self hρ hr hν

/-- The continued positive solution at a node is a positive root of (4.2) at that node. -/
private theorem ls_pathRoot (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) {ν : Site l → ℂ} (h : rootPath E γ ρ m g ω k = some ν) :
    IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) ν := by
  cases k with
  | zero => exact (contStep_spec h).1
  | succ k =>
    simp only [rootPath] at h
    obtain ⟨ν', -, h2⟩ := Option.bind_eq_some_iff.1 h
    exact (contStep_spec h2).1

omit [NeZero l] in
/-- The step of the native diagonal: `X_{j+1} − X_j = √v_j w_j`. -/
private theorem ls_gridX_succ (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (y : Site l) :
    gridX g γ (j + 1) ω y - gridX g γ j ω y = Real.sqrt (g.stepVarN γ j) * drawAt ω j y := by
  unfold gridX
  rw [← Finset.sum_sub_distrib]
  by_cases hj : j < n
  · rw [Finset.sum_eq_single (⟨j, hj⟩ : Fin n)]
    · simp [GridNodes.stepVarN, drawAt, hj]
    · intro b _ hb
      have : (b : ℕ) ≠ j := fun h => hb (Fin.ext h)
      by_cases h1 : (b : ℕ) < j
      · simp [h1, show (b : ℕ) < j + 1 by omega]
      · simp [h1, show ¬ (b : ℕ) < j + 1 by omega]
    · simp
  · have h0 : ∀ b : Fin n, ((if (b : ℕ) < j + 1 then Real.sqrt (g.stepVar γ b) * ω.2.1 b y
        else 0) - if (b : ℕ) < j then Real.sqrt (g.stepVar γ b) * ω.2.1 b y else 0) = 0 :=
      fun b => by
        have : (b : ℕ) < j := by omega
        simp [this, show (b : ℕ) < j + 1 by omega]
    simp only [h0, Finset.sum_const_zero, GridNodes.stepVarN, drawAt, hj, ↓reduceDIte,
      Real.sqrt_zero, zero_mul]

end Path

/-- The margin of a node follows from (13.3) [cl:comparison] with error at most
`min(1, c_g)/8`. -/
private theorem ls_margin {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {p : (Site l → ℝ) × ℝ}
    (hp : 0 ≤ p.2) {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam p.1) E (remVar (1 / 𝔪) p.2) ν)
    {η : ℝ} (hη : η ≤ min 1 cg / 8)
    (h1 : supNorm (fun x => (clData E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ)) +
      opNorm (analyticQ (clData E (1 / 𝔪) m.im p ν).G (clData E (1 / 𝔪) m.im p ν).β -
        refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) p.2) ≤ η)
    (h2 : LoewnerLe ((1 - η) • refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0)
      (fun _ => m)).Lap ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2)
      (clData E (1 / 𝔪) m.im p ν).Lap)
    (h3 : LoewnerLe (clData E (1 / 𝔪) m.im p ν).Lap ((1 + η) • refL (clData E (1 / 𝔪) m.im
      ((0 : Site l → ℝ), 0) (fun _ => m)).Lap ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0)
        (fun _ => m)).β / (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) p.2)) :
    comparisonNode_margin E 𝔪 cg m p ν := by
  have hc1 : min 1 cg ≤ 1 := min_le_left _ _
  have hR := lateSteps_refL_nonneg h𝔪 hcg hm hgap hp
  have hsup : 0 ≤ supNorm (fun x => (clData E (1 / 𝔪) m.im p ν).ν x - m / (m.im : ℂ)) :=
    Real.iSup_nonneg fun _ => norm_nonneg _
  have hop : 0 ≤ opNorm (analyticQ (clData E (1 / 𝔪) m.im p ν).G (clData E (1 / 𝔪) m.im p ν).β -
      refQ (analyticQ (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).G
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β) p.2) :=
    Real.sInf_nonneg fun t ht => ht.1
  refine ⟨hr, by linarith, fun x => ?_, fun f => ?_, fun f => ?_⟩
  · refine (opNormLe_opNorm _ x).trans (mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun a _ => sq_nonneg _))
    exact pow_le_pow_left₀ hop (by linarith) 2
  · exact (lateSteps_smul_mono hR (by linarith : (7 / 8 : ℝ) ≤ 1 - η) f).trans (h2 f)
  · exact (h3 f).trans (lateSteps_smul_mono hR (by linarith : 1 + η ≤ 9 / 8) f)

/-! ### The drift and the noise of `X_x` at a node -/

/-- The arithmetic of the drift of `X_x` after `s₁`: `1 + B'/B ≥ 2/5` and (13.15) [cl:inj] at
`θ = 1/150`. -/
private theorem ls_drift_arith {X Bv Bd M G κ : ℝ} (hX : 0 ≤ X) (hB : 0 < Bv)
    (hG : G ≤ -(1 + Bd / Bv) * X + 6 * M / Bv + 1 / 64) (h25 : 2 / 5 ≤ 1 + Bd / Bv)
    (h1 : M ≤ 1 / 150 * (Bv * X) + κ) (h2 : 6 * κ / Bv ≤ 3 / 64) :
    G ≤ -(7 / 20) * X + 1 / 16 := by
  have e1 : 6 * M / Bv ≤ 6 / 150 * X + 6 * κ / Bv := by
    have e : 6 / 150 * X + 6 * κ / Bv = (6 / 150 * (Bv * X) + 6 * κ) / Bv := by
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (by linarith) hB.le
  have e2 : -(1 + Bd / Bv) * X ≤ -(2 / 5) * X := by nlinarith
  linarith

/-- The drift of `X_x` of §13.9 at a node after `s₁ − 1` along a branch through the node:
`𝓛X_x ≤ −(7/20)X_x + 1/16`, from (13.17) [cl:fourth] with `θ = 1/64`, `1 + B'/B ≥ 2/3` and
(13.15) [cl:inj] at `θ = 1/150`. -/
private theorem ls_nodeDrift {E γ Y κ : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    (hνp : ν p = ν₀) (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (B : ℝ → ℝ) (hB : 0 < B p.2) (h23 : 2 / 3 ≤ 1 + deriv B p.2 / B p.2)
    (hκ : 6 * κ / B p.2 ≤ 3 / 64)
    (hinj : ∀ f : Site l → ℝ,
      ∑ x, (clData E γ Y p ν₀).mass x * f x * ∑ b, (clData E γ Y p ν₀).P x b * f b ≤
        1 / 150 * (∑ x, (clData E γ Y p ν₀).mass x * f x ^ 2) +
          κ * (∑ x, (clData E γ Y p ν₀).mass x * |f x|) ^ 2)
    (x : Site l)
    (hfour : (gen γ (fun p' => (fourthX E γ Y ν B x p' : ℂ)) p).re ≤
        -(1 + deriv B p.2 / B p.2) * fourthX E γ Y ν B x p +
          6 * (∑ i, (branchCl E γ Y ν p).mass i * (branchCl E γ Y ν p).D i x *
            ∑ k, (branchCl E γ Y ν p).P i k * (branchCl E γ Y ν p).D k x) / B p.2 + 1 / 64) :
    (gen γ (fun p' => (fourthX E γ Y ν B x p' : ℂ)) p).re ≤
      -(7 / 20) * fourthX E γ Y (fun _ => ν₀) B x p + 1 / 16 := by
  have hbc : branchCl E γ Y ν p = clData E γ Y p ν₀ := by simp only [branchCl, hνp]
  have hXeq : fourthX E γ Y ν B x p = fourthX E γ Y (fun _ => ν₀) B x p := by
    simp only [fourthX, branchCl, hνp]
  rw [hbc, hXeq] at hfour
  obtain ⟨hy, hmass, -, hward, hP0, hrev, hrow, hBX, -⟩ := highRatioSteps_node hγ hY hr
  set d := clData E γ Y p ν₀ with hd
  have hm : 0 < d.m := by
    have e : d.m = 1 / (γ * Y) := rfl
    rw [e]
    positivity
  have hD0 : ∀ a b, 0 ≤ d.D a b := fun a b =>
    div_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hm.le (hmass a).le) (hmass b).le)
  have hsq := hBX B x hB.ne'
  have hX0 : 0 ≤ fourthX E γ Y (fun _ => ν₀) B x p := by
    have h0 : 0 ≤ ∑ i, d.mass i * d.D i x ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hmass i).le (sq_nonneg _)
    rw [hsq] at h0
    exact nonneg_of_mul_nonneg_right (by linarith) hB
  refine ls_drift_arith (κ := κ) hX0 hB hfour (by linarith) ?_ hκ
  have h := hinj (fun i => d.D i x)
  have e1 : ∑ i, d.mass i * |d.D i x| = 1 := by
    rw [← hward x]
    exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hD0 i x)]
  rw [e1, one_pow, mul_one, hsq] at h
  exact h

/-- The noise of a real function along the native diagonal: `∑_y (∂_{Z_y}F)² = ∑_y |n_yF|²/β`. -/
private theorem ls_lin_sq (γ : ℝ) (F : (Site l → ℝ) × ℝ → ℝ) (p : (Site l → ℝ) × ℝ)
    (hβ : 0 < remVar γ p.2) :
    ∑ y, (fderiv ℝ (fun Z => F (Z, p.2)) p.1 (Pi.single y 1)) ^ 2 =
      (∑ y, ‖noiseCoef γ (fun q => (F q : ℂ)) p y‖ ^ 2) / remVar γ p.2 := by
  rw [eq_div_iff hβ.ne', Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [noiseCoef]
  rw [highRatioSteps_ofReal_fderiv (fun Z => F (Z, p.2)) p.1]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.sq_sqrt hβ.le]
  ring

/-! ### `J₀`, the masses and the grid -/

/-- `J₀ = sup_x B X_x` at a positive root (§13.3): `J₀ ≤ B/2` once every `X_x ≤ 1/2`, and
`X_x ≤ J₀/B`. -/
private theorem ls_JX {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
    {ν : Site l → ℂ} (hr : IsPositiveRoot (respHam q.1) E (remVar γ q.2) ν) (B : ℝ → ℝ)
    (hB : 0 < B q.2) :
    ((∀ x, fourthX E γ Y (fun _ => ν) B x q ≤ 1 / 2) → (clData E γ Y q ν).J 0 ≤ B q.2 / 2) ∧
      (∀ x, fourthX E γ Y (fun _ => ν) B x q ≤ (clData E γ Y q ν).J 0 / B q.2) ∧
      ∀ x, 0 ≤ fourthX E γ Y (fun _ => ν) B x q := by
  obtain ⟨-, hmass, -, -, -, -, -, hBX, hJ, -⟩ := highRatioSteps_node (q := q) hγ hY hr
  have hterm : ∀ x, (∑ b, (clData E γ Y q ν).mass b * (clData E γ Y q ν).rho x b ^ (2 * 0) *
      (clData E γ Y q ν).D x b ^ 2) = B q.2 * fourthX E γ Y (fun _ => ν) B x q := fun x => by
    rw [hJ x, hBX B x hB.ne']
  constructor
  · intro hX
    refine ciSup_le fun x => ?_
    rw [hterm x]
    have := mul_le_mul_of_nonneg_left (hX x) hB.le
    linarith
  refine ⟨fun x => ?_, fun x => ?_⟩
  · rw [le_div_iff₀ hB, mul_comm, ← hterm x]
    exact le_ciSup (f := fun a => ∑ b, (clData E γ Y q ν).mass b *
      (clData E γ Y q ν).rho a b ^ (2 * 0) * (clData E γ Y q ν).D a b ^ 2)
      (Set.finite_range _).bddAbove x
  · have h0 : 0 ≤ ∑ i, (clData E γ Y q ν).mass i * (clData E γ Y q ν).D i x ^ 2 :=
      Finset.sum_nonneg fun i _ => mul_nonneg (hmass i).le (sq_nonneg _)
    rw [hBX B x hB.ne'] at h0
    exact nonneg_of_mul_nonneg_right (by linarith) hB

/-- `J₀` of the data of §13 is nonnegative. -/
theorem lateSteps_J_nonneg {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) :
    0 ≤ (clData E γ Y q ν).J 0 := by
  have hm : ∀ b, 0 ≤ (clData E γ Y q ν).mass b := fun b => by
    simp only [RespData.mass, RespData.h, clData, remVar]
    positivity
  exact Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hm b) (pow_nonneg (by simp only [RespData.rho]; positivity) _))
      (sq_nonneg _)

/-- The masses of the data of §13 within `1 ± δ` of `c₀e^{−s}` once the field is within `η`
of `m/Y`, `3η ≤ δ`, `η ≤ 1`. -/
private theorem ls_mass {E γ Y : ℝ} (hγ : 0 < γ) {m : ℂ} (hY : m.im = Y) (hY0 : 0 < Y)
    {q : (Site l → ℝ) × ℝ} {ν : Site l → ℂ} {η δ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hηδ : 3 * η ≤ δ)
    (hν : supNorm (fun x => (clData E γ Y q ν).ν x - m / (m.im : ℂ)) ≤ η) (x : Site l) :
    (1 - δ) * ((clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)).m * Real.exp (-q.2)) ≤
        (clData E γ Y q ν).mass x ∧
      (clData E γ Y q ν).mass x ≤ (1 + δ) * ((clData E γ Y ((0 : Site l → ℝ), 0)
        (fun _ => m)).β / (clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)).m *
          Real.exp (-q.2)) := by
  have hx : ‖(clData E γ Y q ν).ν x - m / (m.im : ℂ)‖ ≤ η :=
    (le_ciSup (f := fun x => ‖(clData E γ Y q ν).ν x - m / (m.im : ℂ)‖)
      (Set.finite_range _).bddAbove x).trans hν
  have hy : |(clData E γ Y q ν).y x - 1| ≤ η := by
    have e : (clData E γ Y q ν).y x - 1 = ((clData E γ Y q ν).ν x - m / (m.im : ℂ)).im := by
      rw [Complex.sub_im, Complex.div_ofReal_im, div_self (hY ▸ hY0.ne')]
      rfl
    rw [e]
    exact (Complex.abs_im_le_norm _).trans hx
  have e : (clData E γ Y q ν).mass x = (clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)).β /
      (clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)).m * Real.exp (-q.2) *
        (clData E γ Y q ν).y x ^ 2 := by
    simp only [RespData.mass, RespData.h, clData, remVar, neg_zero, Real.exp_zero, mul_one]
    field_simp
  rw [e]
  have hc : 0 < (clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)).β /
      (clData E γ Y ((0 : Site l → ℝ), 0) (fun _ => m)).m * Real.exp (-q.2) := by
    simp only [clData, remVar, neg_zero, Real.exp_zero, mul_one]
    positivity
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  set y := (clData E γ Y q ν).y x
  have hlo : 1 - δ ≤ y ^ 2 := by nlinarith
  have hhi : y ^ 2 ≤ 1 + δ := by nlinarith
  constructor
  · nlinarith
  · nlinarith

section Grid

variable {n : ℕ}

/-- The node times of a grid: `s_0 = 0`, steps between `0` and the mesh, `∑_{j<k} Δs_j = s_k`,
nondecreasing and bounded by the last node. -/
theorem lateSteps_grid (g : GridNodes n) :
    gridTime g 0 = 0 ∧ 0 ≤ g.mesh ∧
      (∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j) ∧
      (∀ j, gridTime g (j + 1) - gridTime g j ≤ g.mesh) ∧
      (∀ k, ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) = gridTime g k) ∧
      Monotone (gridTime g) ∧
      (∀ k, 0 ≤ gridTime g k ∧ gridTime g k ≤ g.time (Fin.last n)) := by
  have h0 : gridTime g 0 = 0 := by
    simp only [gridTime]
    rw [← g.time_zero]
    congr 1
  obtain ⟨hb, hmono⟩ := highRatioSteps_time g
  have hstep : ∀ j, 0 ≤ gridTime g (j + 1) - gridTime g j := fun j =>
    sub_nonneg.2 (hmono j (j + 1) (Nat.le_succ j))
  have hΔ : ∀ k : Fin n, 0 ≤ g.time k.succ - g.time k.castSucc := fun k =>
    sub_nonneg.2 (g.strictMono (Fin.castSucc_lt_succ (i := k))).le
  have hmesh : 0 ≤ g.mesh := Real.iSup_nonneg hΔ
  have hle : ∀ k : Fin n, g.time k.succ - g.time k.castSucc ≤ g.mesh := fun k =>
    le_ciSup (f := fun k : Fin n => g.time k.succ - g.time k.castSucc)
      (Set.finite_range _).bddAbove k
  refine ⟨h0, hmesh, hstep, fun j => ?_, fun k => ?_, fun j k hjk => hmono j k hjk, hb⟩
  · by_cases hj : j < n
    · rw [gridTime_succ_sub g ⟨j, hj⟩]
      exact hle ⟨j, hj⟩
    · have e : gridTime g (j + 1) = gridTime g j := by
        simp only [gridTime]
        congr 2
        omega
      rw [e, sub_self]
      exact hmesh
  · rw [Finset.sum_range_sub (fun j => gridTime g j), h0, sub_zero]

/-- The last node `k₁ ≤ n` of the grid with `s_{k₁} ≤ s₁`. -/
def lateSteps_k1 (g : GridNodes n) (s₁ : ℝ) : ℕ := by
  classical
  exact ((Finset.range (n + 1)).filter fun k => gridTime g k ≤ s₁).sup id

/-- The last node `k₁` with `s_{k₁} ≤ s₁` for `s₁ ≥ 0`: `k₁ ≤ n`, `s_{k₁} ≤ s₁`, every node
`k ≤ n` with `s_k ≤ s₁` is at most `k₁`, every later node has `s_k > s₁`, and
`s_{k₁} ≥ s₁ − δ_g` when `k₁ < n`. -/
theorem lateSteps_k1_facts (g : GridNodes n) {s₁ : ℝ} (hs₁ : 0 ≤ s₁) :
    lateSteps_k1 g s₁ ≤ n ∧ gridTime g (lateSteps_k1 g s₁) ≤ s₁ ∧
      (∀ k ≤ n, gridTime g k ≤ s₁ → k ≤ lateSteps_k1 g s₁) ∧
      (∀ k ≤ n, lateSteps_k1 g s₁ < k → s₁ < gridTime g k) ∧
      (lateSteps_k1 g s₁ < n → s₁ - g.mesh ≤ gridTime g (lateSteps_k1 g s₁)) := by
  classical
  obtain ⟨h0, -, -, hΔm, -, -, -⟩ := lateSteps_grid g
  set S := (Finset.range (n + 1)).filter fun k => gridTime g k ≤ s₁ with hS
  have h0S : 0 ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨by simp, by rw [h0]; exact hs₁⟩
  obtain ⟨k₁, hk₁, he⟩ := Finset.exists_mem_eq_sup S ⟨0, h0S⟩ id
  have hk : lateSteps_k1 g s₁ = k₁ := by
    unfold lateSteps_k1
    exact he
  rw [hS, Finset.mem_filter, Finset.mem_range] at hk₁
  have hle : ∀ k ≤ n, gridTime g k ≤ s₁ → k ≤ lateSteps_k1 g s₁ := fun k hk' hs => by
    rw [hk, show k₁ = id k₁ from rfl, ← he]
    exact Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hs⟩)
  have hlt : ∀ k ≤ n, lateSteps_k1 g s₁ < k → s₁ < gridTime g k := fun k hk' hlt => by
    by_contra h
    have := hle k hk' (not_lt.1 h)
    omega
  refine ⟨by rw [hk]; omega, by rw [hk]; exact hk₁.2, hle, hlt, fun hn => ?_⟩
  have h1 := hlt (lateSteps_k1 g s₁ + 1) (by omega) (by omega)
  have h2 := hΔm (lateSteps_k1 g s₁)
  linarith

end Grid

/-! ### Left Riemann sums of the late envelope -/

/-- The constant of the left Riemann sums of the powers of the late envelope `b₊` of (13.4)
[cl:envelope] up to time `T`: `T(B_*/K)^p + (4e^{1/4}Y^{−4})^p e^{p/4}(1/(10p) + 4/p)`. -/
def lateSteps_rsC (Bs K Y T p : ℝ) : ℝ :=
  T * (Bs / K) ^ p + (4 * Real.exp (1 / 4) * Y ^ (-4 : ℝ)) ^ p *
    (Real.exp (p * (1 / 4)) * (1 / (p * 10) + 1 / (p * (1 / 4))))

/-- The constant of the late Riemann sums is positive. -/
theorem lateSteps_rsC_pos {Bs K Y T p : ℝ} (hBs : 0 ≤ Bs) (hK : 0 < K) (hY : 0 < Y)
    (hT : 0 ≤ T) (hp : 0 < p) : 0 < lateSteps_rsC Bs K Y T p := by
  unfold lateSteps_rsC
  have h1 : 0 ≤ T * (Bs / K) ^ p := by positivity
  have h2 : 0 < (4 * Real.exp (1 / 4) * Y ^ (-4 : ℝ)) ^ p *
      (Real.exp (p * (1 / 4)) * (1 / (p * 10) + 1 / (p * (1 / 4)))) := by positivity
  linarith

/-- A left Riemann sum of `b₊^p`, `0 < p ≤ 1`, over the nodes with `s ≥ s₁ − 1`, along a grid
with mesh at most `1`, up to a node with `s_i ≤ T`: at most the constant `lateSteps_rsC`. -/
theorem lateSteps_rsEnv {n : ℕ} (g : GridNodes n) (hmesh : g.mesh ≤ 1) {Bs K Y s₁ T p : ℝ}
    (hBs : 0 ≤ Bs) (hK : 0 < K) (hY : 0 < Y) (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ)
    (hT : gridTime g i ≤ T) :
    ∑ j ∈ Finset.range i, (gridTime g (j + 1) - gridTime g j) *
      (if s₁ - 1 ≤ gridTime g j then envPlus Bs K Y s₁ (gridTime g j) else 0) ^ p ≤
      lateSteps_rsC Bs K Y T p := by
  obtain ⟨hs0, -, -, hΔm, -, hmono, -⟩ := lateSteps_grid g
  have hc₂ : 0 ≤ 4 * Real.exp (1 / 4) * Y ^ (-4 : ℝ) := by positivity
  have hf0 : ∀ j, 0 ≤ (if s₁ - 1 ≤ gridTime g j then envPlus Bs K Y s₁ (gridTime g j) else 0) :=
    fun j => by
      split_ifs
      · unfold envPlus; positivity
      · exact le_rfl
  have hf : ∀ j, (if s₁ - 1 ≤ gridTime g j then envPlus Bs K Y s₁ (gridTime g j) else 0) ≤
      Bs / K + 4 * Real.exp (1 / 4) * Y ^ (-4 : ℝ) *
        min (Real.exp (10 * (gridTime g j - (s₁ - 1))))
          (Real.exp (-(1 / 4 * (gridTime g j - (s₁ - 1))))) := fun j => by
    have hm0 : 0 ≤ min (Real.exp (10 * (gridTime g j - (s₁ - 1))))
        (Real.exp (-(1 / 4 * (gridTime g j - (s₁ - 1))))) :=
      le_min (Real.exp_pos _).le (Real.exp_pos _).le
    split_ifs with h
    · have hmin : min (Real.exp (10 * (gridTime g j - (s₁ - 1))))
          (Real.exp (-(1 / 4 * (gridTime g j - (s₁ - 1))))) =
          Real.exp (-(1 / 4 * (gridTime g j - (s₁ - 1)))) :=
        min_eq_right (Real.exp_le_exp.2 (by linarith))
      rw [hmin]
      unfold envPlus
      have e : Real.exp (-(gridTime g j - s₁) / 4) =
          Real.exp (1 / 4) * Real.exp (-(1 / 4 * (gridTime g j - (s₁ - 1)))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [e]
      linarith
    · have : 0 ≤ Bs / K := by positivity
      have := mul_nonneg hc₂ hm0
      linarith
  have h := highRatioSteps_rsPow (s := gridTime g) (c := s₁ - 1) hmono
    (fun j => (hΔm j).trans hmesh) (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 1 / 4)
    (by positivity : 0 ≤ Bs / K) hc₂ hp hp1 _ hf0 hf i
  rw [hs0, sub_zero] at h
  unfold lateSteps_rsC
  have : gridTime g i * (Bs / K) ^ p ≤ T * (Bs / K) ^ p :=
    mul_le_mul_of_nonneg_right hT (by positivity)
  linarith

/-- A left Riemann sum of `e^{−as}`, `a > 0`, along a grid with mesh at most `1`:
at most `e^a(1 + 1/a)`. -/
theorem lateSteps_rsExp {n : ℕ} (g : GridNodes n) (hmesh : g.mesh ≤ 1) {a : ℝ} (ha : 0 < a)
    (i : ℕ) :
    ∑ j ∈ Finset.range i, (gridTime g (j + 1) - gridTime g j) * Real.exp (-(a * gridTime g j)) ≤
      Real.exp (a * 1) * (1 / 1 + 1 / a) := by
  obtain ⟨-, -, -, hΔm, -, hmono, hsb⟩ := lateSteps_grid g
  have h := highRatioSteps_rs (s := gridTime g) (M := 1) (a := 1) (b := a) (c := 0) hmono
    one_pos ha (fun j => (hΔm j).trans hmesh) i
  refine le_trans (le_of_eq ?_) h
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := (hsb j).1
  rw [sub_zero, min_eq_right (Real.exp_le_exp.2 (by nlinarith))]

omit [NeZero l] in
/-- `B₃/K ≤ 2b₊`, and `J/K ≤ b₊` once `J ≤ B₃/2`, for `s ≥ s₁ − 2`. -/
theorem lateSteps_envB {Bs K Y s J : ℝ} (hBs : 0 < Bs) (hK : 0 < K) (hY : 0 < Y)
    (hs : 3 * Real.log Y - 2 ≤ s) :
    lateBarrier Bs K Y (3 * Real.log Y) s / K ≤ 2 * envPlus Bs K Y (3 * Real.log Y) s ∧
      (J ≤ lateBarrier Bs K Y (3 * Real.log Y) s / 2 →
        J / K ≤ envPlus Bs K Y (3 * Real.log Y) s) := by
  have hb := lateBarrier_facts Bs K Y (3 * Real.log Y) hBs hK hY
  dsimp only at hb
  have h := hb.2.2.2.2.1 s hs
  constructor
  · rw [div_le_iff₀ hK]
    linarith
  · intro hJ
    rw [div_le_iff₀ hK]
    linarith

/-! ### The sizes of the late Riemann sums -/

/-- `e^{1/4} < 4/3` and `e^{1/2} < 2`. -/
private theorem ls_exp_small : Real.exp (1 / 4) < 4 / 3 ∧ Real.exp (1 / 2) < 2 := by
  have h1 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 4) (by norm_num) (by norm_num)
  have h2 := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2) (by norm_num) (by norm_num)
  norm_num at h1 h2
  exact ⟨h1, h2⟩

/-- `(x^a)³ = x^{3a}` for `x ≥ 0`. -/
private theorem ls_rpow_cube {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 3 = x ^ (3 * a) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num
  ring_nf

/-- `z ≤ 1/2` from `z³ ≤ 1/8`. -/
private theorem ls_cube_le {z : ℝ} (h : z ^ 3 ≤ 1 / 8) : z ≤ 1 / 2 := by
  rcases le_or_gt z (1 / 2) with h' | h'
  · exact h'
  · have : (1 / 2 : ℝ) ^ 3 < z ^ 3 := pow_lt_pow_left₀ h' (by norm_num) (by norm_num)
    norm_num at this
    linarith

/-- The constant of the late Riemann sums for `1/3 ≤ p ≤ 1`, `Y ≥ 1`:
at most `T(B_*/K)^p + 102Y^{−4p}`. -/
theorem lateSteps_rsC_le {Bs K Y T p : ℝ} (hY : 1 ≤ Y) (hp : 1 / 3 ≤ p) (hp1 : p ≤ 1) :
    lateSteps_rsC Bs K Y T p ≤ T * (Bs / K) ^ p + 102 * Y ^ (-(4 * p)) := by
  unfold lateSteps_rsC
  have hY0 : 0 < Y := by linarith
  have hp0 : 0 < p := by linarith
  obtain ⟨he, -⟩ := ls_exp_small
  have he1 : 1 ≤ Real.exp (1 / 4) := Real.one_le_exp (by norm_num)
  have e1 : (4 * Real.exp (1 / 4) * Y ^ (-4 : ℝ)) ^ p =
      (4 * Real.exp (1 / 4)) ^ p * Y ^ (-(4 * p)) := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hY0.le]
    ring_nf
  have h1 : (4 * Real.exp (1 / 4)) ^ p ≤ 16 / 3 := by
    refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hp1).trans ?_
    rw [Real.rpow_one]
    linarith
  have h2 : Real.exp (p * (1 / 4)) ≤ 4 / 3 :=
    (Real.exp_le_exp.2 (by nlinarith)).trans he.le
  have h3 : 1 / (p * 10) + 1 / (p * (1 / 4)) ≤ 12.3 := by
    have e : 1 / (p * 10) + 1 / (p * (1 / 4)) = 4.1 / p := by field_simp; ring
    rw [e, div_le_iff₀ hp0]
    linarith
  have hYp : 0 ≤ Y ^ (-(4 * p)) := by positivity
  rw [e1]
  have h4 : (4 * Real.exp (1 / 4)) ^ p * Y ^ (-(4 * p)) *
      (Real.exp (p * (1 / 4)) * (1 / (p * 10) + 1 / (p * (1 / 4)))) ≤
      16 / 3 * Y ^ (-(4 * p)) * (4 / 3 * 12.3) := by
    have h5 : 0 ≤ Real.exp (p * (1 / 4)) := (Real.exp_pos _).le
    have h6 : 0 ≤ 1 / (p * 10) + 1 / (p * (1 / 4)) := by positivity
    gcongr
  linarith

/-- The first late sum of (13.7) [cl:integrals]: `C_b(1 + u)·rsC(1/2) ≤ (204C_b/c + 1)/Y` for
`1 ≤ Y ≤ u ≤ Y/c`, `K = 𝔪/Y` and `4C_b²B_*u⁷ ≤ 𝔪`. -/
theorem lateSteps_T1 {u Y c 𝔪 Bs Cb : ℝ} (hc : 0 < c) (hY1 : 1 ≤ Y) (hYu : Y ≤ u)
    (hcY : c * u ≤ Y) (h𝔪 : 0 < 𝔪) (hBs : 0 ≤ Bs) (hCb : 0 ≤ Cb)
    (h : 4 * Cb ^ 2 * Bs * u ^ 7 ≤ 𝔪) :
    Cb * (1 + u) * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (1 / 2) ≤ (204 * Cb / c + 1) / Y := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hK : 0 < 𝔪 / Y := div_pos h𝔪 hY0
  have hr := lateSteps_rsC_le (Bs := Bs) (K := 𝔪 / Y) (T := 1 * u) hY1
    (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) (by norm_num)
  have e1 : Bs / (𝔪 / Y) = Bs * Y / 𝔪 := by field_simp
  have e2 : Y ^ (-(4 * (1 / 2 : ℝ))) = 1 / Y ^ 2 := by
    rw [show -(4 * (1 / 2 : ℝ)) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hY0.le,
      Real.rpow_natCast, one_div]
  rw [e1, e2, ← Real.sqrt_eq_rpow] at hr
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (Bs * Y / 𝔪) := ⟨_, rfl⟩
  rw [← hq] at hr
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have hq2 : q ^ 2 = Bs * Y / 𝔪 := by rw [hq]; exact Real.sq_sqrt (by positivity)
  have hkey : 2 * Cb * u ^ 3 * q ≤ 1 := by
    have h0 : 0 ≤ 2 * Cb * u ^ 3 * q := by positivity
    have hsq : (2 * Cb * u ^ 3 * q) ^ 2 ≤ 1 := by
      have e : (2 * Cb * u ^ 3 * q) ^ 2 = 4 * Cb ^ 2 * u ^ 6 * (Bs * Y / 𝔪) := by
        rw [← hq2]; ring
      rw [e]
      calc 4 * Cb ^ 2 * u ^ 6 * (Bs * Y / 𝔪) ≤ 4 * Cb ^ 2 * u ^ 6 * (Bs * u / 𝔪) := by gcongr
        _ = 4 * Cb ^ 2 * Bs * u ^ 7 / 𝔪 := by ring
        _ ≤ 1 := by rw [div_le_one h𝔪]; exact h
    nlinarith
  have hA : Cb * (1 + u) * (1 * u * q) ≤ 1 / Y := by
    have e : 2 * Cb * u ^ 2 * q = 2 * Cb * u ^ 3 * q / u := by field_simp
    calc Cb * (1 + u) * (1 * u * q) = (Cb * q * u) * (1 + u) := by ring
      _ ≤ (Cb * q * u) * (2 * u) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Cb * u ^ 2 * q := by ring
      _ ≤ 1 / u := by rw [e]; exact div_le_div_of_nonneg_right hkey hu0.le
      _ ≤ 1 / Y := one_div_le_one_div_of_le hY0 hYu
  have huY : u ≤ Y / c := by rw [le_div_iff₀ hc]; linarith
  have hB : Cb * (1 + u) * (102 * (1 / Y ^ 2)) ≤ 204 * Cb / c / Y := by
    calc Cb * (1 + u) * (102 * (1 / Y ^ 2)) ≤ Cb * (2 * (Y / c)) * (102 * (1 / Y ^ 2)) := by
          gcongr; linarith
      _ = 204 * Cb / c / Y := by field_simp; ring
  have hC : 0 ≤ Cb * (1 + u) := by positivity
  calc Cb * (1 + u) * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (1 / 2) ≤
        Cb * (1 + u) * (1 * u * q + 102 * (1 / Y ^ 2)) := mul_le_mul_of_nonneg_left hr hC
    _ = Cb * (1 + u) * (1 * u * q) + Cb * (1 + u) * (102 * (1 / Y ^ 2)) := by ring
    _ ≤ 1 / Y + 204 * Cb / c / Y := add_le_add hA hB
    _ = (204 * Cb / c + 1) / Y := by ring

/-- The second late sums of (13.7) [cl:integrals]: `(rsC(2/3) + rsC(1))u ≤ (204/c + 2)/Y` for
`1 ≤ Y ≤ u ≤ Y/c`, `K = 𝔪/Y`, `B_*²u¹¹ ≤ 𝔪²` and `B_*u⁴ ≤ 𝔪`. -/
theorem lateSteps_T2 {u Y c 𝔪 Bs : ℝ} (hc : 0 < c) (hY1 : 1 ≤ Y) (hYu : Y ≤ u)
    (hcY : c * u ≤ Y) (h𝔪 : 0 < 𝔪) (hBs : 0 ≤ Bs) (h1 : Bs ^ 2 * u ^ 11 ≤ 𝔪 ^ 2)
    (h2 : Bs * u ^ 4 ≤ 𝔪) :
    (lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (2 / 3) + lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) 1) * u ≤
      (204 / c + 2) / Y := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hK : 0 < 𝔪 / Y := div_pos h𝔪 hY0
  have huY : u ≤ Y / c := by rw [le_div_iff₀ hc]; linarith
  have e1 : Bs / (𝔪 / Y) = Bs * Y / 𝔪 := by field_simp
  have hx0 : 0 ≤ Bs * Y / 𝔪 := by positivity
  have hxu : Bs * Y / 𝔪 ≤ Bs * u / 𝔪 := by gcongr
  have hr1 := lateSteps_rsC_le (Bs := Bs) (K := 𝔪 / Y) (T := 1 * u) hY1
    (by norm_num : (1 / 3 : ℝ) ≤ 2 / 3) (by norm_num)
  have hr2 := lateSteps_rsC_le (Bs := Bs) (K := 𝔪 / Y) (T := 1 * u) hY1
    (by norm_num : (1 / 3 : ℝ) ≤ 1) le_rfl
  rw [e1] at hr1 hr2
  rw [Real.rpow_one] at hr2
  -- the `𝔪`-terms
  have hA : u * (1 * u * (Bs * Y / 𝔪) ^ (2 / 3 : ℝ)) ≤ 1 / u := by
    obtain ⟨r, hr⟩ : ∃ r, r = (Bs * Y / 𝔪) ^ (2 / 3 : ℝ) := ⟨_, rfl⟩
    rw [← hr]
    have hr0 : 0 ≤ r := hr ▸ Real.rpow_nonneg hx0 _
    have hr3 : r ^ 3 = (Bs * Y / 𝔪) ^ 2 := by
      rw [hr, ls_rpow_cube hx0, show (3 : ℝ) * (2 / 3) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    have hz : (u ^ 3 * r) ^ 3 ≤ 1 := by
      have e : (u ^ 3 * r) ^ 3 = u ^ 9 * (Bs * Y / 𝔪) ^ 2 := by rw [mul_pow, hr3]; ring
      rw [e]
      calc u ^ 9 * (Bs * Y / 𝔪) ^ 2 ≤ u ^ 9 * (Bs * u / 𝔪) ^ 2 := by gcongr
        _ = Bs ^ 2 * u ^ 11 / 𝔪 ^ 2 := by field_simp
        _ ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
    have hz1 : u ^ 3 * r ≤ 1 := (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).1 hz
    rw [le_div_iff₀ hu0]
    nlinarith
  have hB : u * (1 * u * (Bs * Y / 𝔪)) ≤ 1 / u := by
    rw [le_div_iff₀ hu0]
    calc u * (1 * u * (Bs * Y / 𝔪)) * u ≤ u * (1 * u * (Bs * u / 𝔪)) * u := by gcongr
      _ = Bs * u ^ 4 / 𝔪 := by ring
      _ ≤ 1 := by rw [div_le_one h𝔪]; exact h2
  -- the `Y`-terms
  have hYa : Y ^ (-(4 * (2 / 3 : ℝ))) * Y ≤ 1 / Y := by
    rw [← Real.rpow_add_one hY0.ne', one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hYb : Y ^ (-(4 * (1 : ℝ))) * Y ≤ 1 / Y := by
    rw [← Real.rpow_add_one hY0.ne', one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
  have hC : ∀ a : ℝ, 0 ≤ Y ^ a → Y ^ a * Y ≤ 1 / Y → u * (102 * Y ^ a) ≤ 102 / c / Y :=
    fun a h0 h => by
      calc u * (102 * Y ^ a) ≤ Y / c * (102 * Y ^ a) := by gcongr
        _ = 102 / c * (Y ^ a * Y) := by ring
        _ ≤ 102 / c * (1 / Y) := by gcongr
        _ = 102 / c / Y := by ring
  have hC1 := hC _ (by positivity) hYa
  have hC2 := hC _ (by positivity) hYb
  have hu : 1 / u ≤ 1 / Y := one_div_le_one_div_of_le hY0 hYu
  calc (lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (2 / 3) + lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) 1) * u
        = u * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (2 / 3) +
          u * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) 1 := by ring
    _ ≤ u * (1 * u * (Bs * Y / 𝔪) ^ (2 / 3 : ℝ) + 102 * Y ^ (-(4 * (2 / 3 : ℝ)))) +
          u * (1 * u * (Bs * Y / 𝔪) + 102 * Y ^ (-(4 * (1 : ℝ)))) := by gcongr
    _ = u * (1 * u * (Bs * Y / 𝔪) ^ (2 / 3 : ℝ)) + u * (102 * Y ^ (-(4 * (2 / 3 : ℝ)))) +
          (u * (1 * u * (Bs * Y / 𝔪)) + u * (102 * Y ^ (-(4 * (1 : ℝ))))) := by ring
    _ ≤ 1 / Y + 102 / c / Y + (1 / Y + 102 / c / Y) := by
          gcongr
          · exact hA.trans hu
          · exact hB.trans hu
    _ = (204 / c + 2) / Y := by ring

/-- The square late sum: `(C_b(1 + u))²rsC(1) ≤ (1 + 408C_b²/c²)/Y` for `1 ≤ Y ≤ u ≤ Y/c`,
`K = 𝔪/Y` and `4C_b²B_*u⁵ ≤ 𝔪`. -/
theorem lateSteps_T3 {u Y c 𝔪 Bs Cb : ℝ} (hc : 0 < c) (hY1 : 1 ≤ Y) (hYu : Y ≤ u)
    (hcY : c * u ≤ Y) (h𝔪 : 0 < 𝔪) (hBs : 0 ≤ Bs) (h : 4 * Cb ^ 2 * Bs * u ^ 5 ≤ 𝔪) :
    (Cb * (1 + u)) ^ 2 * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) 1 ≤
      (1 + 408 * Cb ^ 2 / c ^ 2) / Y := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hK : 0 < 𝔪 / Y := div_pos h𝔪 hY0
  have huY : u ≤ Y / c := by rw [le_div_iff₀ hc]; linarith
  have hr := lateSteps_rsC_le (Bs := Bs) (K := 𝔪 / Y) (T := 1 * u) hY1
    (by norm_num : (1 / 3 : ℝ) ≤ 1) le_rfl
  have e1 : Bs / (𝔪 / Y) = Bs * Y / 𝔪 := by field_simp
  have e2 : Y ^ (-(4 * (1 : ℝ))) = 1 / Y ^ 4 := by
    rw [show -(4 * (1 : ℝ)) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hY0.le,
      Real.rpow_natCast, one_div]
  rw [e1, e2, Real.rpow_one] at hr
  have hC2 : (Cb * (1 + u)) ^ 2 ≤ 4 * Cb ^ 2 * u ^ 2 := by
    have : (1 + u) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc (Cb * (1 + u)) ^ 2 = Cb ^ 2 * (1 + u) ^ 2 := by ring
      _ ≤ Cb ^ 2 * (2 * u) ^ 2 := by gcongr
      _ = 4 * Cb ^ 2 * u ^ 2 := by ring
  have hA : 4 * Cb ^ 2 * u ^ 2 * (1 * u * (Bs * Y / 𝔪)) ≤ 1 / Y := by
    calc 4 * Cb ^ 2 * u ^ 2 * (1 * u * (Bs * Y / 𝔪)) ≤
          4 * Cb ^ 2 * u ^ 2 * (1 * u * (Bs * u / 𝔪)) := by gcongr
      _ = 4 * Cb ^ 2 * Bs * u ^ 5 / 𝔪 / u := by field_simp
      _ ≤ 1 / u := by
          gcongr
          rw [div_le_one h𝔪]; exact h
      _ ≤ 1 / Y := one_div_le_one_div_of_le hY0 hYu
  have hB : 4 * Cb ^ 2 * u ^ 2 * (102 * (1 / Y ^ 4)) ≤ 408 * Cb ^ 2 / c ^ 2 / Y := by
    calc 4 * Cb ^ 2 * u ^ 2 * (102 * (1 / Y ^ 4)) ≤
          4 * Cb ^ 2 * (Y / c) ^ 2 * (102 * (1 / Y ^ 4)) := by gcongr
      _ = 408 * Cb ^ 2 / c ^ 2 / Y * (1 / Y) := by field_simp; ring
      _ ≤ 408 * Cb ^ 2 / c ^ 2 / Y * 1 := by
          gcongr
          rw [div_le_one hY0]; exact hY1
      _ = _ := mul_one _
  have hr0 : 0 ≤ lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) 1 :=
    (lateSteps_rsC_pos hBs hK hY0 (by linarith) one_pos).le
  calc (Cb * (1 + u)) ^ 2 * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) 1 ≤
        4 * Cb ^ 2 * u ^ 2 * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) 1 :=
        mul_le_mul_of_nonneg_right hC2 hr0
    _ ≤ 4 * Cb ^ 2 * u ^ 2 * (1 * u * (Bs * Y / 𝔪) + 102 * (1 / Y ^ 4)) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = 4 * Cb ^ 2 * u ^ 2 * (1 * u * (Bs * Y / 𝔪)) +
          4 * Cb ^ 2 * u ^ 2 * (102 * (1 / Y ^ 4)) := by ring
    _ ≤ 1 / Y + 408 * Cb ^ 2 / c ^ 2 / Y := add_le_add hA hB
    _ = _ := by ring

/-- The quadratic variation against the Gaussian tail: `512·(2C₄rsC(1/3))·M·u ≤ 1` for
`1 ≤ Y ≤ u ≤ Y/c`, `K = 𝔪/Y`, `8(1024C₄M)³B_*u⁷ ≤ 𝔪` and `8(104448C₄M)³ ≤ c⁴u`. -/
theorem lateSteps_sig {u Y c 𝔪 Bs C₄ M : ℝ} (hc : 0 < c) (hY1 : 1 ≤ Y) (hYu : Y ≤ u)
    (hcY : c * u ≤ Y) (h𝔪 : 0 < 𝔪) (hBs : 0 ≤ Bs) (hC₄ : 0 ≤ C₄) (hM : 0 ≤ M)
    (h1 : 8 * (1024 * C₄ * M) ^ 3 * Bs * u ^ 7 ≤ 𝔪) (h2 : 8 * (104448 * C₄ * M) ^ 3 ≤ c ^ 4 * u) :
    512 * (2 * C₄ * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (1 / 3)) * M * u ≤ 1 := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hK : 0 < 𝔪 / Y := div_pos h𝔪 hY0
  have hr := lateSteps_rsC_le (Bs := Bs) (K := 𝔪 / Y) (T := 1 * u) hY1 le_rfl
    (by norm_num : (1 / 3 : ℝ) ≤ 1)
  have e1 : Bs / (𝔪 / Y) = Bs * Y / 𝔪 := by field_simp
  rw [e1] at hr
  have hx0 : 0 ≤ Bs * Y / 𝔪 := by positivity
  obtain ⟨r, hrr⟩ : ∃ r, r = (Bs * Y / 𝔪) ^ (1 / 3 : ℝ) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Y ^ (-(4 * (1 / 3 : ℝ))) := ⟨_, rfl⟩
  rw [← hrr, ← ht] at hr
  have hr0 : 0 ≤ r := hrr ▸ Real.rpow_nonneg hx0 _
  have ht0 : 0 ≤ t := ht ▸ Real.rpow_nonneg hY0.le _
  have hr3 : r ^ 3 = Bs * Y / 𝔪 := by
    rw [hrr, ls_rpow_cube hx0, show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
  have ht3 : t ^ 3 = 1 / Y ^ 4 := by
    rw [ht, ls_rpow_cube hY0.le, show (3 : ℝ) * -(4 * (1 / 3)) = -((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg hY0.le, Real.rpow_natCast, one_div]
  set A := 1024 * C₄ * M with hA
  have hA0 : 0 ≤ A := by positivity
  have hz1 : A * u * (1 * u * r) ≤ 1 / 2 := by
    refine ls_cube_le ?_
    have e : (A * u * (1 * u * r)) ^ 3 = A ^ 3 * u ^ 6 * (Bs * Y / 𝔪) := by rw [← hr3]; ring
    rw [e]
    calc A ^ 3 * u ^ 6 * (Bs * Y / 𝔪) ≤ A ^ 3 * u ^ 6 * (Bs * u / 𝔪) := by gcongr
      _ = 8 * A ^ 3 * Bs * u ^ 7 / 𝔪 / 8 := by field_simp
      _ ≤ 1 / 8 := by
          gcongr
          rw [div_le_one h𝔪]; exact h1
  have hz2 : A * u * (102 * t) ≤ 1 / 2 := by
    refine ls_cube_le ?_
    have hY4 : (c * u) ^ 4 ≤ Y ^ 4 := pow_le_pow_left₀ (by positivity) hcY 4
    have e : (A * u * (102 * t)) ^ 3 = (102 * A) ^ 3 * u ^ 3 / Y ^ 4 := by
      rw [show (A * u * (102 * t)) ^ 3 = (102 * A) ^ 3 * u ^ 3 * t ^ 3 by ring, ht3]; ring
    rw [e]
    have e2 : (102 * A) ^ 3 = (104448 * C₄ * M) ^ 3 := by rw [hA]; ring
    rw [e2, div_le_iff₀ (by positivity)]
    have h3 : 8 * (104448 * C₄ * M) ^ 3 * u ^ 3 ≤ c ^ 4 * u ^ 4 := by
      have := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ u ^ 3)
      calc 8 * (104448 * C₄ * M) ^ 3 * u ^ 3 ≤ c ^ 4 * u * u ^ 3 := this
        _ = c ^ 4 * u ^ 4 := by ring
    have h4 : c ^ 4 * u ^ 4 = (c * u) ^ 4 := by ring
    nlinarith
  have e : 512 * (2 * C₄ * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (1 / 3)) * M * u =
      A * u * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (1 / 3) := by rw [hA]; ring
  rw [e]
  calc A * u * lateSteps_rsC Bs (𝔪 / Y) Y (1 * u) (1 / 3) ≤ A * u * (1 * u * r + 102 * t) :=
        mul_le_mul_of_nonneg_left hr (by positivity)
    _ = A * u * (1 * u * r) + A * u * (102 * t) := by ring
    _ ≤ 1 / 2 + 1 / 2 := add_le_add hz1 hz2
    _ = 1 := by norm_num

/-- The smallness of (13.17) [cl:fourth] on the late barrier: `(1 + u)(B₃(s)/K)^{1/3} ≤ δ` for
`s ≥ s₁ − 2`, `1 ≤ Y ≤ u ≤ Y/c`, `K = 𝔪/Y`, `2B_*u⁵ ≤ 𝔪` and `136 ≤ c⁴δ³u`. -/
theorem lateSteps_δ4 {u Y c 𝔪 Bs δ s : ℝ} (hc : 0 < c) (hY1 : 1 ≤ Y) (hYu : Y ≤ u)
    (hcY : c * u ≤ Y) (h𝔪 : 0 < 𝔪) (hBs : 0 < Bs) (hδ : 0 ≤ δ) (h1 : 2 * Bs * u ^ 5 ≤ 𝔪)
    (h2 : 136 ≤ c ^ 4 * δ ^ 3 * u) (hs : 3 * Real.log Y - 2 ≤ s) :
    (1 + u) * (lateBarrier Bs (𝔪 / Y) Y (3 * Real.log Y) s / (𝔪 / Y)) ^ (1 / 3 : ℝ) ≤ δ := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hK : 0 < 𝔪 / Y := div_pos h𝔪 hY0
  obtain ⟨-, he2⟩ := ls_exp_small
  have hB := (lateSteps_envB (J := 0) hBs hK hY0 hs).1
  have hb := lateBarrier_facts Bs (𝔪 / Y) Y (3 * Real.log Y) hBs hK hY0
  dsimp only at hb
  have hx0 : 0 ≤ lateBarrier Bs (𝔪 / Y) Y (3 * Real.log Y) s / (𝔪 / Y) :=
    div_nonneg (hBs.le.trans (hb.2.1 s)) hK.le
  have hY4 : Y ^ (-4 : ℝ) = 1 / Y ^ 4 := by
    rw [Real.rpow_neg hY0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]
  have hE : Real.exp (-(s - 3 * Real.log Y) / 4) ≤ 2 :=
    (Real.exp_le_exp.2 (by linarith)).trans he2.le
  have hu4 : u ^ 4 ≥ Y ^ 4 := pow_le_pow_left₀ hY0.le hYu 4
  have hBsK : Bs / (𝔪 / Y) ≤ 1 / (2 * Y ^ 4) := by
    have e1 : Bs / (𝔪 / Y) = Bs * Y / 𝔪 := by field_simp
    rw [e1, div_le_div_iff₀ h𝔪 (by positivity)]
    have : Bs * Y * (2 * Y ^ 4) ≤ Bs * u * (2 * u ^ 4) := by gcongr
    nlinarith
  have henv : envPlus Bs (𝔪 / Y) Y (3 * Real.log Y) s ≤ 17 / 2 / Y ^ 4 := by
    unfold envPlus
    rw [hY4]
    have h3 : 4 * (1 / Y ^ 4) * Real.exp (-(s - 3 * Real.log Y) / 4) ≤ 4 * (1 / Y ^ 4) * 2 :=
      mul_le_mul_of_nonneg_left hE (by positivity)
    have e : 17 / 2 / Y ^ 4 = 1 / (2 * Y ^ 4) + 4 * (1 / Y ^ 4) * 2 := by field_simp; ring
    rw [e]
    linarith
  have hx : lateBarrier Bs (𝔪 / Y) Y (3 * Real.log Y) s / (𝔪 / Y) ≤ (δ / (1 + u)) ^ 3 := by
    refine hB.trans ?_
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hcu : (c * u) ^ 4 ≤ Y ^ 4 := pow_le_pow_left₀ (by positivity) hcY 4
    have h1u : (1 + u) ^ 3 ≤ (2 * u) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    calc 2 * envPlus Bs (𝔪 / Y) Y (3 * Real.log Y) s * (1 + u) ^ 3 ≤
          2 * (17 / 2 / Y ^ 4) * (2 * u) ^ 3 := by gcongr
      _ = 136 * u ^ 3 / Y ^ 4 := by ring
      _ ≤ 136 * u ^ 3 / (c * u) ^ 4 := by gcongr
      _ = 136 / (c ^ 4 * u) := by field_simp
      _ ≤ δ ^ 3 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
  have hδ' : 0 ≤ δ / (1 + u) := by positivity
  have h3 : (lateBarrier Bs (𝔪 / Y) Y (3 * Real.log Y) s / (𝔪 / Y)) ^ (1 / 3 : ℝ) ≤
      δ / (1 + u) := by
    refine (Real.rpow_le_rpow hx0 hx (by norm_num)).trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul hδ']
    norm_num
  calc (1 + u) * (lateBarrier Bs (𝔪 / Y) Y (3 * Real.log Y) s / (𝔪 / Y)) ^ (1 / 3 : ℝ) ≤
        (1 + u) * (δ / (1 + u)) := mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = δ := by field_simp

/-- The tolerance `Δ' = d_M' + √((b_M' + 𝔪^{−1/3})u)` of the claim after (13.7)
[cl:integrals] with `d_M' = max(C_du^{−3/4}, Y^{−.45}) + x₁`,
`b_M' = max(100u^{−7/3}, Y^{−1.3}) + x₂`: `Δ' ≤ (C_d + 1 + C₁ + √(101 + 1/c + C₂))Y^{−.15}`
for `1 ≤ Y ≤ u ≤ Y/c`, `x₁ ≤ C₁/Y`, `x₂u ≤ C₂/Y` and `u² ≤ 𝔪^{1/3}`. -/
theorem lateSteps_Δ {u Y c 𝔪 Cd x₁ x₂ C₁ C₂ : ℝ} (hc : 0 < c) (hY1 : 1 ≤ Y) (hYu : Y ≤ u)
    (hcY : c * u ≤ Y) (h𝔪 : 0 < 𝔪) (hCd : 0 ≤ Cd) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hx₁ : x₁ ≤ C₁ / Y) (hx₂ : x₂ * u ≤ C₂ / Y) (hm : u ^ 2 ≤ 𝔪 ^ (1 / 3 : ℝ)) :
    max (Cd * u ^ (-(3 / 4 : ℝ))) (Y ^ (-(0.45 : ℝ))) + x₁ +
      Real.sqrt ((max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) + x₂ +
        𝔪 ^ (-(1 / 3 : ℝ))) * u) ≤
      (Cd + 1 + C₁ + Real.sqrt (101 + 1 / c + C₂)) * Y ^ (-(0.15 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hu0 : 0 < u := by linarith
  have hYp : ∀ a b : ℝ, a ≤ b → Y ^ a ≤ Y ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hY1 h
  have huY : ∀ a : ℝ, a ≤ 0 → u ^ a ≤ Y ^ a := fun a h =>
    Real.rpow_le_rpow_of_nonpos hY0 hYu h
  have hiY : 1 / Y = Y ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
  have h15 : 0 ≤ Y ^ (-(0.15 : ℝ)) := by positivity
  -- the first tolerance
  have hd1 : max (Cd * u ^ (-(3 / 4 : ℝ))) (Y ^ (-(0.45 : ℝ))) ≤ (Cd + 1) * Y ^ (-(0.15 : ℝ)) := by
    have ha : u ^ (-(3 / 4 : ℝ)) ≤ Y ^ (-(0.15 : ℝ)) :=
      (huY _ (by norm_num)).trans (hYp _ _ (by norm_num))
    have hb : Y ^ (-(0.45 : ℝ)) ≤ Y ^ (-(0.15 : ℝ)) := hYp _ _ (by norm_num)
    refine max_le ?_ ?_
    · have := mul_le_mul_of_nonneg_left ha hCd
      linarith
    · have := mul_nonneg hCd h15
      linarith
  have hd2 : x₁ ≤ C₁ * Y ^ (-(0.15 : ℝ)) := by
    refine hx₁.trans ?_
    rw [div_eq_mul_one_div, hiY]
    exact mul_le_mul_of_nonneg_left (hYp _ _ (by norm_num)) hC₁
  -- the second tolerance
  have hb1 : max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) * u ≤
      (100 + 1 / c) * Y ^ (-(0.3 : ℝ)) := by
    have hm0 : 0 ≤ max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) :=
      le_max_of_le_right (by positivity)
    have hmax : max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) ≤
        100 * u ^ (-(7 / 3 : ℝ)) + Y ^ (-(1.3 : ℝ)) :=
      max_le (by have : 0 ≤ Y ^ (-(1.3 : ℝ)) := by positivity
                 linarith)
        (by have : 0 ≤ 100 * u ^ (-(7 / 3 : ℝ)) := by positivity
            linarith)
    have e1 : u ^ (-(7 / 3 : ℝ)) * u = u ^ (-(4 / 3 : ℝ)) := by
      rw [← Real.rpow_add_one hu0.ne']; norm_num
    have h1 : u ^ (-(4 / 3 : ℝ)) ≤ Y ^ (-(0.3 : ℝ)) :=
      (huY _ (by norm_num)).trans (hYp _ _ (by norm_num))
    have huY' : u ≤ Y / c := by rw [le_div_iff₀ hc]; linarith
    have e2 : Y ^ (-(1.3 : ℝ)) * Y = Y ^ (-(0.3 : ℝ)) := by
      rw [← Real.rpow_add_one hY0.ne']; norm_num
    have h2 : Y ^ (-(1.3 : ℝ)) * u ≤ 1 / c * Y ^ (-(0.3 : ℝ)) := by
      calc Y ^ (-(1.3 : ℝ)) * u ≤ Y ^ (-(1.3 : ℝ)) * (Y / c) :=
            mul_le_mul_of_nonneg_left huY' (by positivity)
        _ = 1 / c * (Y ^ (-(1.3 : ℝ)) * Y) := by ring
        _ = 1 / c * Y ^ (-(0.3 : ℝ)) := by rw [e2]
    calc max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) * u ≤
          (100 * u ^ (-(7 / 3 : ℝ)) + Y ^ (-(1.3 : ℝ))) * u :=
          mul_le_mul_of_nonneg_right hmax hu0.le
      _ = 100 * (u ^ (-(7 / 3 : ℝ)) * u) + Y ^ (-(1.3 : ℝ)) * u := by ring
      _ ≤ 100 * Y ^ (-(0.3 : ℝ)) + 1 / c * Y ^ (-(0.3 : ℝ)) := by
          rw [e1]; gcongr
      _ = (100 + 1 / c) * Y ^ (-(0.3 : ℝ)) := by ring
  have hb2 : x₂ * u ≤ C₂ * Y ^ (-(0.3 : ℝ)) := by
    refine hx₂.trans ?_
    rw [div_eq_mul_one_div, hiY]
    exact mul_le_mul_of_nonneg_left (hYp _ _ (by norm_num)) hC₂
  have hb3 : 𝔪 ^ (-(1 / 3 : ℝ)) * u ≤ Y ^ (-(0.3 : ℝ)) := by
    have hm0 : 0 < 𝔪 ^ (1 / 3 : ℝ) := by positivity
    rw [Real.rpow_neg h𝔪.le]
    calc (𝔪 ^ (1 / 3 : ℝ))⁻¹ * u ≤ (u ^ 2)⁻¹ * u := by gcongr
      _ = 1 / u := by field_simp
      _ ≤ 1 / Y := one_div_le_one_div_of_le hY0 hYu
      _ ≤ Y ^ (-(0.3 : ℝ)) := by rw [hiY]; exact hYp _ _ (by norm_num)
  have hin : (max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) + x₂ + 𝔪 ^ (-(1 / 3 : ℝ))) * u ≤
      (101 + 1 / c + C₂) * Y ^ (-(0.3 : ℝ)) := by
    have e : (max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) + x₂ + 𝔪 ^ (-(1 / 3 : ℝ))) * u =
        max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) * u + x₂ * u +
          𝔪 ^ (-(1 / 3 : ℝ)) * u := by ring
    rw [e]
    linarith
  have hsq : Real.sqrt ((max (100 * u ^ (-(7 / 3 : ℝ))) (Y ^ (-(1.3 : ℝ))) + x₂ +
      𝔪 ^ (-(1 / 3 : ℝ))) * u) ≤ Real.sqrt (101 + 1 / c + C₂) * Y ^ (-(0.15 : ℝ)) := by
    refine (Real.sqrt_le_sqrt hin).trans (le_of_eq ?_)
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (Y ^ _), ← Real.rpow_mul hY0.le]
    norm_num
  calc _ ≤ (Cd + 1) * Y ^ (-(0.15 : ℝ)) + C₁ * Y ^ (-(0.15 : ℝ)) +
        Real.sqrt (101 + 1 / c + C₂) * Y ^ (-(0.15 : ℝ)) := by linarith
    _ = _ := by ring

/-! ### The late barrier against the early bound -/

/-- `e^{3/2} ≤ 7.4`. -/
private theorem ls_exp32 : Real.exp (3 / 2) ≤ 7.4 := by
  have h1 : Real.exp (3 / 2) = Real.exp 1 * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h2 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h3 : Real.exp (1 / 2) ≤ 2.72 := (Real.exp_le_exp.2 (by norm_num)).trans h2
  rw [h1]
  nlinarith [Real.exp_pos 1, Real.exp_pos (1 / 2)]

/-- `e^{s₁} = Y³` and `Y^{−4} = 1/Y⁴` for `s₁ = 3 log Y`, `Y > 0`. -/
private theorem ls_Ypow {Y : ℝ} (hY : 0 < Y) :
    Real.exp (3 * Real.log Y) = Y ^ 3 ∧ Y ^ (-4 : ℝ) = 1 / Y ^ 4 := by
  refine ⟨?_, ?_⟩
  · rw [show 3 * Real.log Y = Real.log (Y ^ 3) by rw [Real.log_pow]; norm_num,
      Real.exp_log (by positivity)]
  · rw [Real.rpow_neg hY.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      one_div]

/-- The late barrier dominates the early bound of (13.4) [cl:envelope]: for `s ≤ s₁ = 3 log Y`
and `Y ≥ 6C`, `K·Ce^{−s}/Y² ≤ B₃(s)/2`. -/
theorem lateSteps_early {Bs K Y Ce s : ℝ} (hBs : 0 < Bs) (hK : 0 < K) (hY : 0 < Y)
    (hCe : 0 ≤ Ce) (hYC : 6 * Ce ≤ Y) (hs : s ≤ 3 * Real.log Y) :
    K * (Ce * Real.exp (-s) / Y ^ 2) ≤ lateBarrier Bs K Y (3 * Real.log Y) s / 2 := by
  obtain ⟨hs₁, hY4⟩ := ls_Ypow hY
  set s₁ := 3 * Real.log Y with hs₁def
  set t := s₁ - s with ht
  have ht0 : 0 ≤ t := by rw [ht]; linarith
  have he : Real.exp (-s) = Real.exp t / Y ^ 3 := by
    rw [← hs₁, ← Real.exp_sub]
    congr 1
    ring
  have hE : Real.exp (-(s - s₁) / 4) = Real.exp (t / 4) := by
    congr 1
    ring
  have hF : Real.exp (4 * (s₁ - 2 - s)) = Real.exp (4 * t - 8) := by
    congr 1
    ring
  have hkey : Real.exp (3 * t / 4) ≤ 7.4 * (1 + Real.exp (4 * t - 8)) := by
    rcases le_total t 2 with h2 | h2
    · have h := (Real.exp_le_exp.2 (by linarith : 3 * t / 4 ≤ 3 / 2)).trans ls_exp32
      have := Real.exp_pos (4 * t - 8)
      linarith
    · have h := Real.exp_le_exp.2 (by linarith : 3 * t / 4 ≤ 3 / 2 + (4 * t - 8))
      rw [Real.exp_add] at h
      have := mul_le_mul_of_nonneg_right ls_exp32 (Real.exp_pos (4 * t - 8)).le
      have := Real.exp_pos (4 * t - 8)
      nlinarith
  have hsplit : Real.exp t = Real.exp (t / 4) * Real.exp (3 * t / 4) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hB : K * (4 * (1 / Y ^ 4) * Real.exp (t / 4)) * (1 + Real.exp (4 * t - 8)) ≤
      lateBarrier Bs K Y s₁ s := by
    unfold lateBarrier envPlus
    rw [hE, hF, hY4]
    have h1 : 0 ≤ Bs / K := by positivity
    have h2 : 0 < 1 + Real.exp (4 * t - 8) := by positivity
    have h3 := mul_le_mul_of_nonneg_left (by linarith :
      4 * (1 / Y ^ 4) * Real.exp (t / 4) ≤ Bs / K + 4 * (1 / Y ^ 4) * Real.exp (t / 4)) hK.le
    exact mul_le_mul_of_nonneg_right h3 h2.le
  refine le_trans ?_ (div_le_div_of_nonneg_right hB (by norm_num))
  rw [he]
  have hY5 : 0 < Y ^ 5 := by positivity
  have hq : 0 < Real.exp (t / 4) := Real.exp_pos _
  have hc : Ce * Real.exp (3 * t / 4) ≤ 2 * Y * (1 + Real.exp (4 * t - 8)) := by
    have := mul_le_mul_of_nonneg_left hkey hCe
    have h2 : 0 < 1 + Real.exp (4 * t - 8) := by positivity
    nlinarith
  have e1 : K * (Ce * (Real.exp t / Y ^ 3) / Y ^ 2) =
      K / Y ^ 5 * Real.exp (t / 4) * (Ce * Real.exp (3 * t / 4)) := by
    rw [hsplit]; field_simp
  have e2 : K * (4 * (1 / Y ^ 4) * Real.exp (t / 4)) * (1 + Real.exp (4 * t - 8)) / 2 =
      K / Y ^ 5 * Real.exp (t / 4) * (2 * Y * (1 + Real.exp (4 * t - 8))) := by
    field_simp
    norm_num
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

/-- The start of the late ratio of (13.17) [cl:fourth]: for `s₁ − 1 ≤ s ≤ s₁ = 3 log Y` and
`Y ≥ 6C`, `K·Ce^{−s}/Y² ≤ B₃(s)/8`. -/
theorem lateSteps_X0 {Bs K Y Ce s : ℝ} (hBs : 0 < Bs) (hK : 0 < K) (hY : 0 < Y)
    (hCe : 0 ≤ Ce) (hYC : 6 * Ce ≤ Y) (hs1 : 3 * Real.log Y - 1 ≤ s)
    (hs : s ≤ 3 * Real.log Y) :
    K * (Ce * Real.exp (-s) / Y ^ 2) ≤ lateBarrier Bs K Y (3 * Real.log Y) s / 8 := by
  obtain ⟨hs₁, hY4⟩ := ls_Ypow hY
  set s₁ := 3 * Real.log Y with hs₁def
  have he : Real.exp (-s) ≤ Real.exp 1 / Y ^ 3 := by
    rw [← hs₁, ← Real.exp_sub]
    exact Real.exp_le_exp.2 (by linarith)
  have hE : 1 ≤ Real.exp (-(s - s₁) / 4) := Real.one_le_exp (by linarith)
  have hB : K * (4 * (1 / Y ^ 4)) ≤ lateBarrier Bs K Y s₁ s := by
    unfold lateBarrier envPlus
    rw [hY4]
    have h1 : 0 ≤ Bs / K := by positivity
    have h2 : 1 ≤ 1 + Real.exp (4 * (s₁ - 2 - s)) := by linarith [Real.exp_pos (4 * (s₁ - 2 - s))]
    have h4 : 0 ≤ 4 * (1 / Y ^ 4) := by positivity
    have h3 : 4 * (1 / Y ^ 4) ≤ Bs / K + 4 * (1 / Y ^ 4) * Real.exp (-(s - s₁) / 4) := by
      nlinarith
    have h5 := mul_le_mul_of_nonneg_left h3 hK.le
    have h6 : 0 ≤ K * (Bs / K + 4 * (1 / Y ^ 4) * Real.exp (-(s - s₁) / 4)) := by
      have := mul_nonneg h4 (Real.exp_pos (-(s - s₁) / 4)).le
      exact mul_nonneg hK.le (by linarith)
    nlinarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hB (by norm_num))
  have h2 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have h3 : K * (Ce * Real.exp (-s) / Y ^ 2) ≤ K * (Ce * (Real.exp 1 / Y ^ 3) / Y ^ 2) := by
    gcongr
  refine h3.trans ?_
  have e1 : K * (Ce * (Real.exp 1 / Y ^ 3) / Y ^ 2) = K / Y ^ 4 * (Ce * Real.exp 1 / Y) := by
    field_simp
  have e2 : K * (4 * (1 / Y ^ 4)) / 8 = K / Y ^ 4 * (1 / 2) := by
    field_simp; norm_num
  rw [e1, e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ hY]
  nlinarith

/-! ### The induction of §13.9 off the failure events -/

section Core

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*}
variable {cg Cg CL aρ 𝔪 E K Bs sθ Cθ δθ Ca Cs Δ dM bM dMe bMe Ce C₄ Cb Kx r₁ tc : ℝ}
  {m : ℂ} {g : GridNodes n} {ω : GridSpace (Site l) n Ωs}

set_option hygiene false
local notation "§ρ" => (((l : ℝ) ^ 2) ^ (-aρ))
local notation "§B" => lateBarrier Bs K m.im (3 * Real.log m.im)
local notation "§k₁" => lateSteps_k1 g (3 * Real.log m.im)
local notation "§ν[" k "]" => (rootPath E (1 / 𝔪) §ρ m g ω k).getD 0
local notation "§p[" k "]" => ((gridX g (1 / 𝔪) k ω, gridTime g k) : (Site l → ℝ) × ℝ)
local notation "§D[" k "]" => clData E (1 / 𝔪) m.im §p[k] §ν[k]
local notation "§D0" => clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
local notation "§τ" => hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) §ρ m g §B dM bM ω
local notation "§br[" k "]" => fun q => (contStep E (1 / 𝔪) §ρ q §ν[k]).getD 0
local notation "§T" => (1 * Real.log 𝔪)

variable (h𝔪1 : 1 ≤ 𝔪) (hY1 : 1 ≤ m.im) (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m)
  (hgap : FreeGapHyp l 𝔪 E m cg Cg) (hl4 : 𝔪 ^ 4 ≤ (l : ℝ))
  (hT : g.time (Fin.last n) ≤ 1 * Real.log 𝔪)
  (hη0 : 0 ≤ Cs * Δ) (hη : Cs * Δ ≤ min 1 cg / 8) (hηθ : 3 * (Cs * Δ) ≤ δθ)
  (hcmp : ∀ k ≤ min §τ n, (rootPath E (1 / 𝔪) §ρ m g ω k).isSome ∧
    supNorm (fun x => (§D[k]).ν x - m / (m.im : ℂ)) +
      opNorm (analyticQ (§D[k]).G (§D[k]).β - refQ (analyticQ (§D0).G (§D0).β) (gridTime g k)) ≤
        Cs * Δ ∧
    (IsUnit (1 - analyticQ (§D[k]).G (§D[k]).β).det ∧
      OpNormLe (1 - analyticQ (§D[k]).G (§D[k]).β)⁻¹ Ca) ∧
    LoewnerLe ((1 - Cs * Δ) • refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k)) (§D[k]).Lap ∧
    LoewnerLe (§D[k]).Lap ((1 + Cs * Δ) • refL (§D0).Lap ((§D0).β / (§D0).m) (gridTime g k)))
  (hinj : ∀ (s : ℝ) (d : RespData l), (∀ x, 0 < d.mass x) →
    (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
    (∀ a, ∑ b, d.P a b = 1) →
    (∀ x, (1 - δθ) * ((§D0).β / (§D0).m * Real.exp (-s)) ≤ d.mass x ∧
      d.mass x ≤ (1 + δθ) * ((§D0).β / (§D0).m * Real.exp (-s))) →
    LoewnerLe ((1 - δθ) • refL (§D0).Lap ((§D0).β / (§D0).m) s) d.Lap →
    LoewnerLe d.Lap ((1 + δθ) • refL (§D0).Lap ((§D0).β / (§D0).m) s) →
    sθ ≤ s → 𝔪 * Real.exp (s / 2) / m.im ^ (3 / 2 : ℝ) ≤ l →
    ∀ f : Site l → ℝ,
      ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤ 1 / 150 * (∑ x, d.mass x * f x ^ 2) +
        (if s ≤ 2 * Real.log (Real.log 𝔪) then 𝔪 ^ (0.6 : ℝ) else Cθ) *
          (∑ x, d.mass x * |f x|) ^ 2)
  (hbranch : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ 1 * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ → ∃ U : Set ((Site l → ℝ) × ℝ),
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪
        (fun q => (contStep E (1 / 𝔪) §ρ q ν₀).getD 0) U p ∧
      (contStep E (1 / 𝔪) §ρ p ν₀).getD 0 = ν₀)
  (hfour : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
    (p : (Site l → ℝ) × ℝ) (x : Site l),
    BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
    (branchCl E (1 / 𝔪) m.im ν p).J 0 ≤ §B p.2 → 3 * Real.log m.im - 2 ≤ p.2 →
    (gen (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν §B x p' : ℂ)) p).re ≤
        -(1 + deriv §B p.2 / §B p.2) * fourthX E (1 / 𝔪) m.im ν §B x p +
          6 * (∑ i, (branchCl E (1 / 𝔪) m.im ν p).mass i * (branchCl E (1 / 𝔪) m.im ν p).D i x *
            ∑ k, (branchCl E (1 / 𝔪) m.im ν p).P i k * (branchCl E (1 / 𝔪) m.im ν p).D k x) /
              §B p.2 + 1 / 64 ∧
      ∑ j, ‖noiseCoef (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν §B x p' : ℂ)) p j‖ ^ 2 ≤
        C₄ * (§B p.2 / K) ^ (1 / 3 : ℝ))
  (hbq : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
    (p : (Site l → ℝ) × ℝ),
    BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
    bQty (branchCl E (1 / 𝔪) m.im ν p) ≤ Cb * (1 + Real.log 𝔪) *
      Real.sqrt ((branchCl E (1 / 𝔪) m.im ν p).J 0 / K))
  (hBs : 0 < Bs) (hK : 1 / (1 / 𝔪 * m.im) = K) (hK0 : 0 < K)
  (hκ : ∀ s, 6 * Cθ / §B s ≤ 3 / 64)
  (hsθ : sθ ≤ 3 * Real.log m.im - 1)
  (hll : 2 * Real.log (Real.log 𝔪) < 3 * Real.log m.im - 1)
  (hmesh1 : g.mesh ≤ 1) (hCb : 0 < Cb)
  (hearly : ∀ k ≤ n, gridTime g k ≤ 3 * Real.log m.im →
    (comparisonInts E (1 / 𝔪) §ρ m g ω k).1 ≤ dMe ∧
      (comparisonInts E (1 / 𝔪) §ρ m g ω k).2 ≤ bMe ∧
      (§D[k]).J 0 / (§D[k]).m ≤ Ce * Real.exp (-(gridTime g k)) / m.im ^ 2)
  (hCe : 0 ≤ Ce) (hYCe : 6 * Ce ≤ m.im)
  (hdM : dMe + Cb * (1 + Real.log 𝔪) * lateSteps_rsC Bs K m.im §T (1 / 2) ≤ dM)
  (hbM : bMe + (lateSteps_rsC Bs K m.im §T (2 / 3) + lateSteps_rsC Bs K m.im §T 1) ≤ bM)
  (hexp : ∀ (x : Site l) (k : ℕ), comparisonStep_good E 𝔪 cg §ρ m g ω k →
    (∀ a b, |hiStep_quadProc E 𝔪 cg §ρ m g §B x k ω a b| ≤ Kx) ∧
    (k < n → ‖gridX g (1 / 𝔪) (k + 1) ω - gridX g (1 / 𝔪) k ω‖ +
        (gridTime g (k + 1) - gridTime g k) < r₁ →
      rootPath E (1 / 𝔪) §ρ m g ω (k + 1) = some ((contStep E (1 / 𝔪) §ρ
        (gridX g (1 / 𝔪) (k + 1) ω, gridTime g (k + 1)) §ν[k]).getD 0) ∧
      |fourthX E (1 / 𝔪) m.im (fun _ => §ν[k + 1]) §B x §p[k + 1] -
          fourthX E (1 / 𝔪) m.im (fun _ => §ν[k]) §B x §p[k] -
          (gridTime g (k + 1) - gridTime g k) * (gen (1 / 𝔪) (fun q =>
            (fourthX E (1 / 𝔪) m.im (fun q' => (contStep E (1 / 𝔪) §ρ q' §ν[k]).getD 0) §B x q :
              ℂ)) §p[k]).re -
          (∑ y, (gridX g (1 / 𝔪) (k + 1) ω - gridX g (1 / 𝔪) k ω) y *
            hiStep_linProc E 𝔪 cg §ρ m g §B x k ω y) -
          g.stepVarN (1 / 𝔪) k / 2 * (drawAt ω k ⬝ᵥ (hiStep_quadProc E 𝔪 cg §ρ m g §B x k ω *ᵥ
            drawAt ω k) - (hiStep_quadProc E 𝔪 cg §ρ m g §B x k ω).trace)| ≤
        Kx * (‖gridX g (1 / 𝔪) (k + 1) ω - gridX g (1 / 𝔪) k ω‖ ^ 3 +
          (gridTime g (k + 1) - gridTime g k) ^ (3 / 2 : ℝ))))
  (hmax : ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
    Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if §k₁ ≤ j ∧ j < min §τ n then
      hiStep_linProc E 𝔪 cg §ρ m g §B x j ω else 0) y * drawAt ω j y < 1 / 16)
  (hmax' : ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
    Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if §k₁ ≤ j ∧ j < min §τ n then
      -hiStep_linProc E 𝔪 cg §ρ m g §B x j ω else 0) y * drawAt ω j y < 1 / 16)
  (hch : ∀ (x : Site l), ∀ i ≤ n, |∑ j ∈ Finset.range i, g.stepVarN (1 / 𝔪) j *
    (drawAt ω j ⬝ᵥ ((if §k₁ ≤ j ∧ j < min §τ n then hiStep_quadProc E 𝔪 cg §ρ m g §B x j ω
      else 0) *ᵥ drawAt ω j) - Matrix.trace (if §k₁ ≤ j ∧ j < min §τ n then
        hiStep_quadProc E 𝔪 cg §ρ m g §B x j ω else 0))| < 1 / 32)
  (hball : ∀ j < n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
    (gridTime g (j + 1) - gridTime g j) < r₁)
  (hcube : ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 < tc)
  (hKx : 0 ≤ Kx) (hrem : Kx * tc + Kx * (Real.sqrt g.mesh * (1 * Real.log 𝔪)) ≤ 1 / 64)

include h𝔪1 hcg hm hgap hη hcmp in
/-- Up to the stop `τ₃` the continued solution is a positive root at the node, the margin
holds and the node is good. -/
private theorem ls_at {k : ℕ} (hk : k ≤ min §τ n) :
    rootPath E (1 / 𝔪) §ρ m g ω k = some §ν[k] ∧
      IsPositiveRoot (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
        §ν[k] ∧
      comparisonNode_margin E 𝔪 cg m §p[k] §ν[k] ∧
      comparisonStep_good E 𝔪 cg §ρ m g ω k := by
  obtain ⟨hs, h1, -, h2, h3⟩ := hcmp k hk
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hs
  have hνe : (rootPath E (1 / 𝔪) §ρ m g ω k).getD 0 = ν := by rw [hν, Option.getD_some]
  have hroot := ls_pathRoot E (1 / 𝔪) §ρ m g ω k hν
  rw [← hνe] at hroot
  have hmarg : comparisonNode_margin E 𝔪 cg m §p[k] §ν[k] :=
    ls_margin (by linarith) hcg hm hgap ((highRatioSteps_time g).1 k).1 hroot hη h1 h2 h3
  exact ⟨by rw [hνe]; exact hν, hroot, hmarg, hs, hmarg⟩

include h𝔪1 hY1 hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hll in
/-- (13.15) [cl:inj] at `θ = 1/150` at a node up to the stop `τ₃` with `s ≥ s₁ − 1`. -/
private theorem ls_injAt {k : ℕ} (hk : k ≤ min §τ n) (hsθ' : sθ ≤ gridTime g k)
    (hs : 3 * Real.log m.im - 1 ≤ gridTime g k) (f : Site l → ℝ) :
    ∑ x, (§D[k]).mass x * f x * ∑ b, (§D[k]).P x b * f b ≤
      1 / 150 * (∑ x, (§D[k]).mass x * f x ^ 2) + Cθ * (∑ x, (§D[k]).mass x * |f x|) ^ 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := by linarith
  obtain ⟨-, hroot, -, -⟩ := ls_at h𝔪1 hcg hm hgap hη hcmp hk
  obtain ⟨-, h1, -, h2, h3⟩ := hcmp k hk
  obtain ⟨-, hmass, -, -, hP0, hrev, hrow, -⟩ := highRatioSteps_node (q := §p[k]) hγ hY hroot
  have hs0 := ((highRatioSteps_time g).1 k).1
  have hsT : gridTime g k ≤ Real.log 𝔪 := by
    have := ((highRatioSteps_time g).1 k).2.trans hT
    linarith
  have hR := lateSteps_refL_nonneg h𝔪0 hcg hm hgap hs0
  have hsup : 0 ≤ opNorm (analyticQ (§D[k]).G (§D[k]).β -
      refQ (analyticQ (§D0).G (§D0).β) (gridTime g k)) := Real.sInf_nonneg fun t ht => ht.1
  have hν : supNorm (fun x => (§D[k]).ν x - m / (m.im : ℂ)) ≤ Cs * Δ :=
    (le_add_of_nonneg_right hsup).trans h1
  have hc1 : min 1 cg ≤ 1 := min_le_left _ _
  have hη1 : Cs * Δ ≤ 1 := by linarith only [hη, hc1]
  have hηδ : Cs * Δ ≤ δθ := by linarith only [hηθ, hη0]
  have h := hinj (gridTime g k) (§D[k]) hmass hrev hP0 hrow
    (ls_mass hγ rfl hY hη0 hη1 hηθ hν) (fun f => ?_) (fun f => ?_) hsθ' ?_ f
  · have h' : ¬ gridTime g k ≤ 2 * Real.log (Real.log 𝔪) := by linarith
    simp only [h', ↓reduceIte] at h
    exact h
  · exact (lateSteps_smul_mono hR (by linarith only [hηδ] : 1 - δθ ≤ 1 - Cs * Δ) f).trans (h2 f)
  · exact (h3 f).trans (lateSteps_smul_mono hR (by linarith only [hηδ] : 1 + Cs * Δ ≤ 1 + δθ) f)
  · have hY32 : 1 ≤ m.im ^ (3 / 2 : ℝ) := Real.one_le_rpow hY1 (by norm_num)
    have he : Real.exp (gridTime g k / 2) ≤ 𝔪 := by
      rw [← Real.exp_log h𝔪0]
      exact Real.exp_le_exp.2 (by have := Real.log_nonneg h𝔪1; linarith)
    rw [div_le_iff₀ (by linarith)]
    have h1' : 𝔪 ^ 2 ≤ 𝔪 ^ 4 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    have h2' := mul_le_mul_of_nonneg_left he h𝔪0.le
    have hl0 : (0 : ℝ) ≤ l := by positivity
    have h3' : (l : ℝ) ≤ l * m.im ^ (3 / 2 : ℝ) := le_mul_of_one_le_right hl0 hY32
    nlinarith

include h𝔪1 hY1 hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBs hK0 hκ hsθ hll in
/-- The drift of `X_x` of §13.9 at a node up to the stop `τ₃` with `s ≥ s₁ − 1` and `J₀ ≤ B₃`:
`𝓛X_x ≤ −(7/20)X_x + 1/16` along the continuation step. -/
private theorem ls_driftAt {k : ℕ} (hk : k ≤ min §τ n)
    (hs : 3 * Real.log m.im - 1 ≤ gridTime g k)
    (hJ : (§D[k]).J 0 ≤ §B (gridTime g k)) (x : Site l) :
    (gen (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im §br[k] §B x p' : ℂ)) §p[k]).re ≤
      -(7 / 20) * fourthX E (1 / 𝔪) m.im (fun _ => §ν[k]) §B x §p[k] + 1 / 16 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := by linarith
  obtain ⟨-, hroot, hmarg, -⟩ := ls_at h𝔪1 hcg hm hgap hη hcmp hk
  have hs0 := ((highRatioSteps_time g).1 k).1
  have hsT : gridTime g k ≤ 1 * Real.log 𝔪 := ((highRatioSteps_time g).1 k).2.trans hT
  obtain ⟨U, hBS, hνp⟩ := hbranch §p[k] §ν[k] hs0 hsT hmarg
  have hJ' : (branchCl E (1 / 𝔪) m.im §br[k] §p[k]).J 0 ≤ §B (§p[k]).2 := by
    simp only [branchCl, hνp]
    exact hJ
  have hb := lateBarrier_facts Bs K m.im (3 * Real.log m.im) hBs hK0 hY
  dsimp only at hb
  obtain ⟨-, hBlo, -, -, -, hB23, -⟩ := hb
  have hBpos : 0 < §B (gridTime g k) := lt_of_lt_of_le hBs (hBlo _)
  refine ls_nodeDrift (κ := Cθ) (p := §p[k]) (ν₀ := §ν[k]) (ν := §br[k]) hγ hY
    hνp hroot §B hBpos (hB23 _ hs) (hκ _) (fun f => ?_) x
    (hfour _ U _ x hBS hJ' (by simp only; linarith)).1
  exact ls_injAt h𝔪1 hY1 hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hll hk (hsθ.trans hs) hs f

omit [NeZero l] in
/-- `v(N/r) ≤ Δc` from `v ≤ rΔ` and `N ≤ c`. -/
private theorem ls_capArith {v r N Δ c : ℝ} (hr : 0 < r) (hN0 : 0 ≤ N)
    (hΔ : 0 ≤ Δ) (hv : v ≤ r * Δ) (hN : N ≤ c) : v * (N / r) ≤ Δ * c := by
  calc v * (N / r) ≤ r * Δ * (N / r) := mul_le_mul_of_nonneg_right hv (div_nonneg hN0 hr.le)
    _ = Δ * N := by field_simp
    _ ≤ Δ * c := mul_le_mul_of_nonneg_left hN hΔ

omit [NeZero l] in
/-- A sum of nonnegative terms over `a, …, a + b − 1` is at most the sum over `0, …, a + b − 1`. -/
private theorem ls_shift_le (F : ℕ → ℝ) (hF : ∀ j, 0 ≤ F j) (a b : ℕ) :
    ∑ x ∈ Finset.range b, F (a + x) ≤ ∑ j ∈ Finset.range (a + b), F j := by
  rw [Finset.sum_range_add]
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range a) => hF j
  linarith

omit [NeZero l] in
/-- A sum whose terms vanish below `a` is the sum of the shifted terms. -/
private theorem ls_shift_eq {M : Type*} [AddCommMonoid M] (F : ℕ → M) (a b : ℕ)
    (hF : ∀ j < a, F j = 0) :
    ∑ j ∈ Finset.range (a + b), F j = ∑ x ∈ Finset.range b, F (a + x) := by
  rw [Finset.sum_range_add, Finset.sum_eq_zero fun j hj => hF j (Finset.mem_range.1 hj),
    zero_add]

include h𝔪1 hY1 hT hbranch hfour hBs hK0 hmesh1 in
/-- The quadratic variation of the first-order coefficient of `X_x` of §13.9, stopped at `τ₃`
and started at `k₁`, along the grid, through the noise bound of (13.17) [cl:fourth] and the
Riemann sum of `b₊^{1/3}`. -/
theorem lateSteps_cap (hC₄ : 0 ≤ C₄) (hdM0 : 0 ≤ dM) (hbM0 : 0 ≤ bM) (x : Site l) :
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, (if §k₁ ≤ j ∧ j < min §τ n then
      hiStep_linProc E 𝔪 cg §ρ m g §B x j ω else 0) y ^ 2 ≤
    2 * C₄ * lateSteps_rsC Bs K m.im §T (1 / 3) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := by linarith
  have hs₁0 : 0 ≤ 3 * Real.log m.im := by have := Real.log_nonneg hY1; linarith
  obtain ⟨-, -, hΔ0, -, -, hmono, hsb⟩ := lateSteps_grid g
  obtain ⟨-, -, -, -, hk1lo⟩ := lateSteps_k1_facts g hs₁0
  have hb := lateBarrier_facts Bs K m.im (3 * Real.log m.im) hBs hK0 hY
  dsimp only at hb
  obtain ⟨-, hBlo, -, -, -, -, -⟩ := hb
  have hf0 : ∀ j, 0 ≤ (if 3 * Real.log m.im - 1 ≤ gridTime g j then
      envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) := fun j => by
    split_ifs
    · unfold envPlus; positivity
    · exact le_rfl
  have hterm : ∀ j, g.stepVarN (1 / 𝔪) j * ∑ y, (if §k₁ ≤ j ∧ j < min §τ n then
      hiStep_linProc E 𝔪 cg §ρ m g §B x j ω else 0) y ^ 2 ≤
      2 * C₄ * ((gridTime g (j + 1) - gridTime g j) *
        (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 3 : ℝ)) := by
    intro j
    obtain ⟨-, hv, -⟩ := highRatioSteps_stepVar g hγ.le j
    have hR0 : 0 ≤ 2 * C₄ * ((gridTime g (j + 1) - gridTime g j) *
        (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 3 : ℝ)) := by
      have := hΔ0 j
      have := hf0 j
      positivity
    by_cases hj : §k₁ ≤ j ∧ j < min §τ n
    · simp only [hj, and_self, ↓reduceIte]
      have hjn : j < n := lt_of_lt_of_le hj.2 (min_le_right _ _)
      have hsj : 3 * Real.log m.im - 1 ≤ gridTime g j := by
        have h1 := hk1lo (lt_of_le_of_lt hj.1 hjn)
        have h2 := hmono hj.1
        linarith
      simp only [hsj, ↓reduceIte]
      by_cases hgood : comparisonStep_good E 𝔪 cg §ρ m g ω j
      · have hlin : ∀ y, hiStep_linProc E 𝔪 cg §ρ m g §B x j ω y =
            fderiv ℝ (fun Z => fourthX E (1 / 𝔪) m.im §br[j] §B x (Z, (§p[j]).2)) (§p[j]).1
              (Pi.single y 1) := fun y => by
          simp only [hiStep_linProc, hgood, ↓reduceIte]
        simp only [hlin]
        have hrem : 0 < remVar (1 / 𝔪) (§p[j]).2 := by unfold remVar; positivity
        rw [ls_lin_sq (1 / 𝔪) (fourthX E (1 / 𝔪) m.im §br[j] §B x) §p[j] hrem]
        have hs0 := ((highRatioSteps_time g).1 j).1
        have hsT : gridTime g j ≤ 1 * Real.log 𝔪 := ((highRatioSteps_time g).1 j).2.trans hT
        obtain ⟨U, hBS, hνp⟩ := hbranch §p[j] §ν[j] hs0 hsT hgood.2
        have hJ : (branchCl E (1 / 𝔪) m.im §br[j] §p[j]).J 0 ≤ §B (§p[j]).2 := by
          simp only [branchCl, hνp]
          exact (hiStop_prefix E (1 / 𝔪) §ρ m g §B hdM0 hbM0 ω).2 j
            (lt_of_lt_of_le hj.2 (min_le_left _ _))
        have hN := (hfour _ U _ x hBS hJ (by simp only; linarith)).2
        have hBK : §B (gridTime g j) / K ≤
            2 * envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) :=
          (lateSteps_envB (J := 0) hBs hK0 hY (by linarith)).1
        have he0 : 0 ≤ envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) := by
          unfold envPlus; positivity
        have hBpos : 0 < §B (gridTime g j) / K := div_pos (lt_of_lt_of_le hBs (hBlo _)) hK0
        have hpow : (§B (gridTime g j) / K) ^ (1 / 3 : ℝ) ≤
            2 * envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) ^ (1 / 3 : ℝ) := by
          refine (Real.rpow_le_rpow hBpos.le hBK (by norm_num)).trans ?_
          rw [Real.mul_rpow (by norm_num) he0]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg he0 _)
          have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (1 / 3 : ℝ) ≤ 1)
          simpa using this
        have hN' := hN.trans (mul_le_mul_of_nonneg_left hpow hC₄)
        have h := ls_capArith hrem (Finset.sum_nonneg fun _ _ => by positivity) (hΔ0 j) hv hN'
        calc _ ≤ _ := h
          _ = _ := by ring
      · simp only [hiStep_linProc, hgood, ↓reduceIte, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
        have := hΔ0 j
        have : 0 ≤ envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) := by
          unfold envPlus; positivity
        positivity
    · simp only [hj, ↓reduceIte, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, mul_zero]
      exact hR0
  have hR := lateSteps_rsEnv (s₁ := 3 * Real.log m.im) g hmesh1 hBs.le hK0 hY
    (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) n ((hsb n).2.trans hT)
  calc _ ≤ ∑ j ∈ Finset.range n, 2 * C₄ * ((gridTime g (j + 1) - gridTime g j) *
        (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 3 : ℝ)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = 2 * C₄ * ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) *
        (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 3 : ℝ) := by
        rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hR (by positivity)

include h𝔪1 hcg hm hgap hT hη hcmp hbranch hbq in
/-- (13.9) [cl:basic] at a node up to the stop `τ₃`: `b ≤ C_b(1 + log 𝔪)√(J₀/K)`. -/
private theorem ls_bq {k : ℕ} (hk : k ≤ min §τ n) :
    bQty (§D[k]) ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ((§D[k]).J 0 / K) := by
  obtain ⟨-, -, hmarg, -⟩ := ls_at h𝔪1 hcg hm hgap hη hcmp hk
  have hs0 := ((highRatioSteps_time g).1 k).1
  have hsT : gridTime g k ≤ 1 * Real.log 𝔪 := ((highRatioSteps_time g).1 k).2.trans hT
  obtain ⟨U, hBS, hνp⟩ := hbranch §p[k] §ν[k] hs0 hsT hmarg
  have hb := hbq _ U _ hBS
  simp only [branchCl, hνp] at hb
  exact hb

include h𝔪1 hY1 hcg hm hgap hT hη hcmp hbranch hbq hBs hK hK0 hmesh1 hCb hearly hdM hbM in
/-- Both sums of (13.7) [cl:integrals] at a node `i ≤ n` from `J₀ ≤ B₃/2` at the earlier nodes
up to the stop: the sums to `min(i, k₁)` from the early bounds, the rest through (13.9)
[cl:basic] and the Riemann sums of `b₊`. -/
private theorem ls_ints {i : ℕ} (hin : i ≤ n)
    (hi : ∀ j < i, j ≤ min §τ n ∧ (§D[j]).J 0 ≤ §B (gridTime g j) / 2) :
    (comparisonInts E (1 / 𝔪) §ρ m g ω i).1 ≤ dM ∧
      (comparisonInts E (1 / 𝔪) §ρ m g ω i).2 ≤ bM := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := by linarith
  have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hs₁0 : 0 ≤ 3 * Real.log m.im := by have := Real.log_nonneg hY1; linarith
  obtain ⟨-, -, hΔ0, -, -, hmono, hsb⟩ := lateSteps_grid g
  obtain ⟨-, hk1s, -, -, hk1lo⟩ := lateSteps_k1_facts g hs₁0
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, i₀ = min i §k₁ := ⟨_, rfl⟩
  have hi₀i : i₀ ≤ i := hi₀ ▸ min_le_left _ _
  have hi₀n : i₀ ≤ n := hi₀i.trans hin
  have hi₀s : gridTime g i₀ ≤ 3 * Real.log m.im :=
    (hmono (hi₀ ▸ min_le_right _ _)).trans hk1s
  obtain ⟨he1, he2, -⟩ := hearly i₀ hi₀n hi₀s
  have hlate : ∀ j, i₀ ≤ j → j < i → 3 * Real.log m.im - 1 ≤ gridTime g j := by
    intro j hj1 hj2
    have hk : §k₁ < i := by
      by_contra h
      have : i₀ = i := by rw [hi₀]; exact min_eq_left (not_lt.1 h)
      omega
    have e : i₀ = §k₁ := by rw [hi₀]; exact min_eq_right hk.le
    have h1 := hk1lo (by omega)
    have h2 := hmono (show §k₁ ≤ j by omega)
    linarith
  have hf0 : ∀ j, 0 ≤ (if 3 * Real.log m.im - 1 ≤ gridTime g j then
      envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) := fun j => by
    split_ifs
    · unfold envPlus; positivity
    · exact le_rfl
  have hm' : ∀ j, (§D[j]).m = K := fun j => hK
  have hε : ∀ j, i₀ ≤ j → j < i → (§D[j]).J 0 / (§D[j]).m ≤
      (if 3 * Real.log m.im - 1 ≤ gridTime g j then
        envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) := by
    intro j h1 h2
    have hs := hlate j h1 h2
    simp only [hs, ↓reduceIte]
    rw [hm']
    exact (lateSteps_envB hBs hK0 hY (by linarith)).2 (hi j h2).2
  have hε0 : ∀ j, 0 ≤ (§D[j]).J 0 / (§D[j]).m := fun j => by
    rw [hm']
    exact div_nonneg (lateSteps_J_nonneg hγ hY _ _) hK0.le
  have hC0 : 0 ≤ Cb * (1 + Real.log 𝔪) := by positivity
  have hterm1 : ∀ j, i₀ ≤ j → j < i → (gridTime g (j + 1) - gridTime g j) *
      (Real.sqrt ((§D[j]).J 0 / (§D[j]).m) + supNorm (§D[j]).v) ≤
        Cb * (1 + Real.log 𝔪) * ((gridTime g (j + 1) - gridTime g j) *
          (if 3 * Real.log m.im - 1 ≤ gridTime g j then
            envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 2 : ℝ)) := by
    intro j h1 h2
    have hb := ls_bq h𝔪1 hcg hm hgap hT hη hcmp hbranch hbq (hi j h2).1
    have hop : 0 ≤ opNorm (§D[j]).Vc := Real.sInf_nonneg fun t ht => ht.1
    have hsq : Real.sqrt ((§D[j]).J 0 / K) ≤
        (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (hm' j ▸ hε j h1 h2)
    have h2' := mul_le_mul_of_nonneg_left hsq hC0
    unfold bQty at hb
    rw [hm'] at hb ⊢
    have h3 : Real.sqrt ((§D[j]).J 0 / K) + supNorm (§D[j]).v ≤
        Cb * (1 + Real.log 𝔪) * (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 2 : ℝ) := by
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (hΔ0 j)
    linarith
  have hterm2 : ∀ j, i₀ ≤ j → j < i → (gridTime g (j + 1) - gridTime g j) *
      (((§D[j]).J 0 / (§D[j]).m) ^ (2 / 3 : ℝ) + (§D[j]).J 0 / (§D[j]).m) ≤
        (gridTime g (j + 1) - gridTime g j) * (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (2 / 3 : ℝ) +
        (gridTime g (j + 1) - gridTime g j) * (if 3 * Real.log m.im - 1 ≤ gridTime g j then
          envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 : ℝ) := by
    intro j h1 h2
    have h3 := Real.rpow_le_rpow (hε0 j) (hε j h1 h2) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h4 := hε j h1 h2
    rw [Real.rpow_one, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (hΔ0 j)
  have hR := fun (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) =>
    lateSteps_rsEnv (s₁ := 3 * Real.log m.im) g hmesh1 hBs.le hK0 hY hp hp1 i
      ((hsb i).2.trans hT)
  have hIco : ∀ p : ℝ, ∑ j ∈ Finset.Ico i₀ i, (gridTime g (j + 1) - gridTime g j) *
      (if 3 * Real.log m.im - 1 ≤ gridTime g j then
        envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ p ≤
      ∑ j ∈ Finset.range i, (gridTime g (j + 1) - gridTime g j) *
      (if 3 * Real.log m.im - 1 ≤ gridTime g j then
        envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ p := fun p =>
    Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.2 (Finset.mem_Ico.1 hj).2)
      fun j _ _ => mul_nonneg (hΔ0 j) (Real.rpow_nonneg (hf0 j) _)
  constructor
  · simp only [comparisonInts] at he1 ⊢
    rw [← Finset.sum_range_add_sum_Ico _ hi₀i]
    have h2 : ∑ j ∈ Finset.Ico i₀ i, (gridTime g (j + 1) - gridTime g j) *
        (Real.sqrt ((§D[j]).J 0 / (§D[j]).m) + supNorm (§D[j]).v) ≤
        Cb * (1 + Real.log 𝔪) * lateSteps_rsC Bs K m.im §T (1 / 2) := by
      calc _ ≤ ∑ j ∈ Finset.Ico i₀ i, Cb * (1 + Real.log 𝔪) *
            ((gridTime g (j + 1) - gridTime g j) *
              (if 3 * Real.log m.im - 1 ≤ gridTime g j then
                envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun j hj =>
              hterm1 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2
        _ = Cb * (1 + Real.log 𝔪) * ∑ j ∈ Finset.Ico i₀ i,
            (gridTime g (j + 1) - gridTime g j) *
              (if 3 * Real.log m.im - 1 ≤ gridTime g j then
                envPlus Bs K m.im (3 * Real.log m.im) (gridTime g j) else 0) ^ (1 / 2 : ℝ) := by
            rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left ((hIco _).trans
            (hR (1 / 2) (by norm_num) (by norm_num))) hC0
    linarith
  · simp only [comparisonInts] at he2 ⊢
    rw [← Finset.sum_range_add_sum_Ico _ hi₀i]
    have h2 : ∑ j ∈ Finset.Ico i₀ i, (gridTime g (j + 1) - gridTime g j) *
        (((§D[j]).J 0 / (§D[j]).m) ^ (2 / 3 : ℝ) + (§D[j]).J 0 / (§D[j]).m) ≤
        lateSteps_rsC Bs K m.im §T (2 / 3) + lateSteps_rsC Bs K m.im §T 1 := by
      refine (Finset.sum_le_sum fun j hj =>
        hterm2 j (Finset.mem_Ico.1 hj).1 (Finset.mem_Ico.1 hj).2).trans ?_
      rw [Finset.sum_add_distrib]
      exact add_le_add ((hIco _).trans (hR (2 / 3) (by norm_num) (by norm_num)))
        ((hIco _).trans (hR 1 (by norm_num) le_rfl))
    linarith

include h𝔪1 hY1 hcg hm hgap hT hη hcmp hbranch hbq hBs hK hK0 hmesh1 hCb hearly hdM hbM in
/-- The stop `τ₃` of §13.9 has not occurred at a node `k ≤ n` once `J₀ ≤ B₃/2` at every
earlier node up to the stop. -/
private theorem ls_tau {k : ℕ} (hk : k ≤ n)
    (hi : ∀ j < k, j ≤ min §τ n ∧ (§D[j]).J 0 ≤ §B (gridTime g j) / 2) : k ≤ min §τ n := by
  have hY : 0 < m.im := by linarith
  have hb := lateBarrier_facts Bs K m.im (3 * Real.log m.im) hBs hK0 hY
  dsimp only at hb
  obtain ⟨-, hBlo, -, -, -, -, -⟩ := hb
  refine le_min ?_ hk
  unfold hiStop
  refine Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    fun i hi' => ((hi i hi').2.trans (half_le_self (lt_of_lt_of_le hBs (hBlo _)).le)),
    fun i hi' => ?_⟩)
  exact ls_ints h𝔪1 hY1 hcg hm hgap hT hη hcmp hbranch hbq hBs hK hK0 hmesh1 hCb hearly hdM hbM
    (hi'.trans hk) (fun j hj => hi j (by omega))

include h𝔪1 hY1 hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBs hK hK0 hκ hsθ hll
  hmesh1 hearly hCe hYCe hexp hmax hmax' hch hball hcube hKx hrem in
/-- The ratio of (13.17) [cl:fourth] at a node `k > k₁` up to the stop `τ₃`: `X_x ≤ 1/2`, by the
damped recursion of `X_x` from `k₁` with the drift `−(7/20)X_x + 1/16`, the start
`X_x(k₁) ≤ 1/8`, the linear and quadratic martingales below `1/16` and `1/64`, and the cubic
remainders. -/
private theorem ls_Xk {k : ℕ} (hkτ : k ≤ min §τ n) (hk₁ : §k₁ < k)
    (hi : ∀ j < k, (§D[j]).J 0 ≤ §B (gridTime g j) / 2) (x : Site l) :
    fourthX E (1 / 𝔪) m.im (fun _ => §ν[k]) §B x §p[k] ≤ 1 / 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := by linarith
  have hs₁0 : 0 ≤ 3 * Real.log m.im := by have := Real.log_nonneg hY1; linarith
  have hkn : k ≤ n := hkτ.trans (min_le_right _ _)
  obtain ⟨hs0', hmesh0, hΔ0, hΔm, hssum, hmono, hsb⟩ := lateSteps_grid g
  obtain ⟨-, hk1s, -, -, hk1lo⟩ := lateSteps_k1_facts g hs₁0
  have hk1 : 3 * Real.log m.im - 1 ≤ gridTime g §k₁ := by
    have := hk1lo (by omega)
    linarith
  have hb := lateBarrier_facts Bs K m.im (3 * Real.log m.im) hBs hK0 hY
  dsimp only at hb
  obtain ⟨-, hBlo, -, -, -, -, -⟩ := hb
  have hBpos : ∀ s, 0 < §B s := fun s => lt_of_lt_of_le hBs (hBlo s)
  obtain ⟨a, ha⟩ : ∃ a, a = §k₁ := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, k = a + c := ⟨k - a, by omega⟩
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun i => fourthX E (1 / 𝔪) m.im (fun _ => §ν[a + i]) §B x
      §p[a + i] := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, L = fun i => ∑ j ∈ Finset.range i,
      ∑ y, (gridX g (1 / 𝔪) (a + j + 1) ω - gridX g (1 / 𝔪) (a + j) ω) y *
        hiStep_linProc E 𝔪 cg §ρ m g §B x (a + j) ω y := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℝ, Q = fun i => ∑ j ∈ Finset.range i,
      g.stepVarN (1 / 𝔪) (a + j) / 2 * (drawAt ω (a + j) ⬝ᵥ
        (hiStep_quadProc E 𝔪 cg §ρ m g §B x (a + j) ω *ᵥ drawAt ω (a + j)) -
          (hiStep_quadProc E 𝔪 cg §ρ m g §B x (a + j) ω).trace) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun j => Kx * (‖gridX g (1 / 𝔪) (j + 1) ω -
      gridX g (1 / 𝔪) j ω‖ ^ 3 + (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
  -- the step inequality
  have hstep : ∀ j < c, X (j + 1) - (1 - 7 / 20 * (gridTime g (a + j + 1) -
      gridTime g (a + j))) * X j ≤ 1 / 16 * (gridTime g (a + j + 1) - gridTime g (a + j)) +
        (L (j + 1) - L j) + (Q (j + 1) - Q j) + r (a + j) := by
    intro j hj
    have hjτ : a + j ≤ min §τ n := by omega
    have hjn : a + j < n := by omega
    obtain ⟨-, -, -, hgood⟩ := ls_at h𝔪1 hcg hm hgap hη hcmp hjτ
    have hsj : 3 * Real.log m.im - 1 ≤ gridTime g (a + j) := by
      have := hmono (show §k₁ ≤ a + j by omega)
      linarith
    have hdr := ls_driftAt h𝔪1 hY1 hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBs hK0
      hκ hsθ hll hjτ hsj ((hi (a + j) (by omega)).trans (half_le_self (hBpos _).le)) x
    obtain ⟨-, habs⟩ := (hexp x (a + j) hgood).2 hjn (hball (a + j) hjn)
    have h1 := (abs_le.1 habs).2
    have h2 := mul_le_mul_of_nonneg_left hdr (hΔ0 (a + j))
    have e : (gridTime g (a + j + 1) - gridTime g (a + j)) *
        (-(7 / 20) * fourthX E (1 / 𝔪) m.im (fun _ => §ν[a + j]) §B x §p[a + j] + 1 / 16) =
        -(7 / 20) * ((gridTime g (a + j + 1) - gridTime g (a + j)) *
          fourthX E (1 / 𝔪) m.im (fun _ => §ν[a + j]) §B x §p[a + j]) +
          1 / 16 * (gridTime g (a + j + 1) - gridTime g (a + j)) := by ring
    rw [e] at h2
    simp only [hX, hL, hQ, hr, Finset.sum_range_succ, add_sub_cancel_left, ← add_assoc]
    linarith
  -- the martingales
  have hLb : ∀ i ≤ c, |L i| ≤ 1 / 16 := by
    intro i hi'
    have hin : a + i ≤ n := by omega
    have e1 : ∀ (c' : ℝ) (F : ℕ → Site l → ℝ), (∀ j, a ≤ j → j < a + i →
        F j = c' • hiStep_linProc E 𝔪 cg §ρ m g §B x j ω) →
        ∑ j ∈ Finset.range (a + i), (1 : ℝ) * Real.sqrt (g.stepVarN (1 / 𝔪) j) *
          ∑ y, (if §k₁ ≤ j ∧ j < min §τ n then F j else 0) y * drawAt ω j y = c' * L i := by
      intro c' F hF
      rw [ls_shift_eq _ a i (fun j hj => by
        have : ¬ (§k₁ ≤ j ∧ j < min §τ n) := fun h => by omega
        simp only [this, ↓reduceIte, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero]),
        hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have hjτ : §k₁ ≤ a + j ∧ a + j < min §τ n := ⟨by omega, by omega⟩
      simp only [hjτ, and_self, ↓reduceIte]
      rw [hF (a + j) (by omega) (by omega), Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.sub_apply, ls_gridX_succ, Pi.smul_apply, smul_eq_mul]
      ring
    have h1 := hmax x (a + i) hin
    have h2 := hmax' x (a + i) hin
    rw [e1 1 _ (fun j _ _ => (one_smul _ _).symm)] at h1
    rw [e1 (-1) _ (fun j _ _ => by rw [neg_one_smul])] at h2
    rw [abs_le]
    constructor <;> linarith
  have hQb : ∀ i ≤ c, |Q i| ≤ 1 / 64 := by
    intro i hi'
    have hin : a + i ≤ n := by omega
    have h1 := hch x (a + i) hin
    have e1 : ∑ j ∈ Finset.range (a + i), g.stepVarN (1 / 𝔪) j *
        (drawAt ω j ⬝ᵥ ((if §k₁ ≤ j ∧ j < min §τ n then hiStep_quadProc E 𝔪 cg §ρ m g §B x j ω
          else 0) *ᵥ drawAt ω j) - Matrix.trace (if §k₁ ≤ j ∧ j < min §τ n then
            hiStep_quadProc E 𝔪 cg §ρ m g §B x j ω else 0)) = 2 * Q i := by
      rw [ls_shift_eq _ a i (fun j hj => by
        have : ¬ (§k₁ ≤ j ∧ j < min §τ n) := fun h => by omega
        simp only [this, ↓reduceIte, Matrix.zero_mulVec, dotProduct_zero, Matrix.trace_zero,
          sub_zero, mul_zero]), hQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have hjτ : §k₁ ≤ a + j ∧ a + j < min §τ n := ⟨by omega, by omega⟩
      simp only [hjτ, and_self, ↓reduceIte]
      ring
    rw [e1, abs_mul, abs_two] at h1
    linarith
  have hr0 : ∀ j < c, 0 ≤ r (a + j) := fun j _ => by
    rw [hr]
    have := hΔ0 (a + j)
    positivity
  have hdamp := highRatioSteps_damp (a := 7 / 20) (b := 1 / 16) (cL := 1 / 16) (cQ := 1 / 64)
    (by norm_num) (by norm_num) (Δ := fun j => gridTime g (a + j + 1) - gridTime g (a + j))
    (fun j => hΔ0 (a + j))
    (fun j => by have := (hΔm (a + j)).trans hmesh1; have := hΔ0 (a + j); linarith)
    X L Q (fun j => r (a + j)) c
    (by rw [hL]; simp) (by rw [hQ]; simp) hLb hQb hr0 hstep
  -- the start
  have hX0 : |X 0| ≤ 1 / 8 := by
    have h0τ : a ≤ min §τ n := by omega
    obtain ⟨-, hroot, -, -⟩ := ls_at h𝔪1 hcg hm hgap hη hcmp h0τ
    obtain ⟨-, hle, hnn⟩ := ls_JX (q := §p[a]) hγ hY hroot §B (hBpos _)
    have ha0 : a ≤ n := by omega
    have hsa : gridTime g a ≤ 3 * Real.log m.im := by rw [ha]; exact hk1s
    obtain ⟨-, -, hε⟩ := hearly a ha0 hsa
    have hm' : (§D[a]).m = K := hK
    rw [hm', div_le_iff₀ hK0] at hε
    have h8 := lateSteps_X0 (s := gridTime g a) hBs hK0 hY hCe hYCe (by rw [ha]; exact hk1) hsa
    have h1 := hle x
    have h2 := hnn x
    have h3 : (§D[a]).J 0 / §B (gridTime g a) ≤ 1 / 8 := by
      rw [div_le_iff₀ (hBpos _)]
      have : (§D[a]).J 0 ≤ K * (Ce * Real.exp (-gridTime g a) / m.im ^ 2) := by
        rw [mul_comm]; exact hε
      linarith
    rw [hX, abs_le]
    simp only [add_zero]
    constructor <;> linarith
  -- the cubic remainders
  have hrsum : ∑ j ∈ Finset.range c, r (a + j) ≤ 1 / 64 := by
    have hc' : ∑ j ∈ Finset.range c, ‖gridX g (1 / 𝔪) (a + j + 1) ω -
        gridX g (1 / 𝔪) (a + j) ω‖ ^ 3 ≤ tc := by
      refine le_trans ?_ hcube.le
      refine (ls_shift_le (fun j => ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3)
        (fun j => by positivity) a c).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun j _ _ => by positivity
    have hd : ∀ j, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
        Real.sqrt g.mesh * (gridTime g (j + 1) - gridTime g j) := fun j => by
      have hΔ := hΔ0 j
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hΔ (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hΔm j)) hΔ
    have hd' : ∑ j ∈ Finset.range c, (gridTime g (a + j + 1) - gridTime g (a + j)) ^
        (3 / 2 : ℝ) ≤ Real.sqrt g.mesh * (1 * Real.log 𝔪) := by
      refine (Finset.sum_le_sum fun j _ => hd (a + j)).trans ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      refine (ls_shift_le (fun j => gridTime g (j + 1) - gridTime g j) hΔ0 a c).trans ?_
      rw [hssum, ← hc]
      exact (hsb k).2.trans hT
    simp only [hr]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have := mul_le_mul_of_nonneg_left (add_le_add hc' hd') hKx
    linarith
  have hfin : X c ≤ 1 / 2 := by
    have := hdamp
    norm_num at this
    linarith
  rw [hX] at hfin
  simp only [← hc] at hfin
  exact hfin

include h𝔪1 hY1 hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hbq hBs hK hK0 hκ hsθ hll
  hmesh1 hCb hearly hCe hYCe hdM hbM hexp hmax hmax' hch hball hcube hKx hrem in
/-- Off the failure events of §13.9 every node lies before the stop `τ₃`, has `J₀ ≤ B₃/2`, and
satisfies (13.9) [cl:basic]: `b ≤ C_b(1 + log 𝔪)√(J₀/K)`. -/
theorem lateSteps_core :
    ∀ k ≤ n, k ≤ min §τ n ∧ (§D[k]).J 0 ≤ §B (gridTime g k) / 2 ∧
      bQty (§D[k]) ≤ Cb * (1 + Real.log 𝔪) * Real.sqrt ((§D[k]).J 0 / K) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hY : 0 < m.im := by linarith
  have hs₁0 : 0 ≤ 3 * Real.log m.im := by have := Real.log_nonneg hY1; linarith
  have hmono := (highRatioSteps_time g).2
  obtain ⟨-, hk1s, hk1le, -, -⟩ := lateSteps_k1_facts g hs₁0
  have hb := lateBarrier_facts Bs K m.im (3 * Real.log m.im) hBs hK0 hY
  dsimp only at hb
  obtain ⟨-, hBlo, -, -, -, -, -⟩ := hb
  have hBpos : ∀ s, 0 < §B s := fun s => lt_of_lt_of_le hBs (hBlo s)
  have hind : ∀ k, k ≤ n → k ≤ min §τ n ∧ (§D[k]).J 0 ≤ §B (gridTime g k) / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      have hi : ∀ j < k, j ≤ min §τ n ∧ (§D[j]).J 0 ≤ §B (gridTime g j) / 2 := fun j hj =>
        ih j hj (by omega)
      have hkτ := ls_tau h𝔪1 hY1 hcg hm hgap hT hη hcmp hbranch hbq hBs hK hK0 hmesh1 hCb
        hearly hdM hbM hk hi
      refine ⟨hkτ, ?_⟩
      by_cases hs : gridTime g k ≤ 3 * Real.log m.im
      · obtain ⟨-, -, hε⟩ := hearly k hk hs
        have hm' : (§D[k]).m = K := hK
        rw [hm', div_le_iff₀ hK0] at hε
        have h := lateSteps_early (s := gridTime g k) hBs hK0 hY hCe hYCe hs
        rw [mul_comm] at hε
        linarith
      · have hk₁ : §k₁ < k := by
          by_contra h
          exact hs ((hmono _ _ (not_lt.1 h)).trans hk1s)
        obtain ⟨-, hroot, -, -⟩ := ls_at h𝔪1 hcg hm hgap hη hcmp hkτ
        exact (ls_JX (q := §p[k]) hγ hY hroot §B (hBpos _)).1 fun x =>
          ls_Xk h𝔪1 hY1 hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBs hK hK0 hκ hsθ
            hll hmesh1 hearly hCe hYCe hexp hmax hmax' hch hball hcube hKx hrem hkτ hk₁
            (fun j hj => (hi j hj).2) x
  intro k hk
  obtain ⟨hkτ, hJ⟩ := hind k hk
  exact ⟨hkτ, hJ, ls_bq h𝔪1 hcg hm hgap hT hη hcmp hbranch hbq hkτ⟩

end Core

end Anderson2D.Evol
