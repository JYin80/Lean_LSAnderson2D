module

public import Anderson2D.Evol.HighStep
public import Anderson2D.Evol.HighBarrier
public import Anderson2D.Evol.HighRatioSteps

/-!
# §13.3 in the high ratio

The successful history of §13.3 up to `s₁ = 3 log Y`, its measurability in the past of the last
node with `s ≤ s₁`, and the bound on its failure probability in the high ratio
`(log 𝔪)² < |E|/η`.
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
private theorem hrm_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hst h

/-- The reference form `𝓛̄_s = 𝒰_s^{-1}` of (13.1) is nonnegative. -/
private theorem hrm_refL_nonneg {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ}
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

/-- The free root is a positive root of (4.2) at the state `(0, 0)`. -/
private theorem hrm_root0 (E γ : ℝ) (hγ : 0 < γ) (m : ℂ) (hm : FreeRoot l E γ m) :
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
private theorem hrm_contStep_self {E γ ρ : ℝ} (hρ : 0 ≤ ρ) {p : (Site l → ℝ) × ℝ}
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
private theorem hrm_node0 (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) :
    gridX g γ 0 ω = 0 ∧ gridTime g 0 = 0 := by
  refine ⟨funext fun x => by simp [gridX], ?_⟩
  simp only [gridTime]
  rw [← g.time_zero]
  congr 1

/-- The continued positive solution at node `0` is the free root once it exists. -/
private theorem hrm_path0 (E γ ρ : ℝ) (hγ : 0 < γ) (hρ : 0 ≤ ρ) (m : ℂ)
    (hm : FreeRoot l E γ m) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (h : (rootPath E γ ρ m g ω 0).isSome) : (rootPath E γ ρ m g ω 0).getD 0 = fun _ => m := by
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 h
  rw [hν, Option.getD_some]
  obtain ⟨h1, h2⟩ := hrm_node0 g γ ω
  have hr : IsPositiveRoot (respHam (gridX g γ 0 ω, gridTime g 0).1) E
      (remVar γ (gridX g γ 0 ω, gridTime g 0).2) (fun _ => m) := by
    simp only [h1, h2]
    exact hrm_root0 E γ hγ m hm
  exact hrm_contStep_self hρ hr hν

/-- The continued positive solution at a node is a positive root of (4.2) at that node. -/
private theorem hrm_pathRoot (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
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
private theorem hrm_gridX_succ (g : GridNodes n) (γ : ℝ) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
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

/-- The margin of a node follows from (13.3) with error at most `min(1, c_g)/8`. -/
private theorem hrm_margin {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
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
  have hR := hrm_refL_nonneg h𝔪 hcg hm hgap hp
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
  · exact (hrm_smul_mono hR (by linarith : (7 / 8 : ℝ) ≤ 1 - η) f).trans (h2 f)
  · exact (h3 f).trans (hrm_smul_mono hR (by linarith : 1 + η ≤ 9 / 8) f)

/-! ### The drift and the noise of `X_x` at a node -/

/-- The arithmetic of the drift of `X_x` in §13.3: in the first phase `B'/B ≥ 9` and the Markov
bound, in the second `1 + B'/B ≥ 2/5` and (13.15) at `θ = 1/150`. -/
private theorem hrm_drift_arith {X Bv Bd M G κ : ℝ} (hX : 0 ≤ X) (hB : 0 < Bv)
    (hG : G ≤ -(1 + Bd / Bv) * X + 6 * M / Bv + 1 / 64) (hM : M ≤ Bv * X)
    (h25 : 2 / 5 ≤ 1 + Bd / Bv)
    (hph : 9 ≤ Bd / Bv ∨ (M ≤ 1 / 150 * (Bv * X) + κ ∧ 6 * κ / Bv ≤ 3 / 64)) :
    G ≤ -(7 / 20) * X + 1 / 16 := by
  rcases hph with h | ⟨h1, h2⟩
  · have e1 : 6 * M / Bv ≤ 6 * X := by
      rw [div_le_iff₀ hB]
      nlinarith
    have e2 : -(1 + Bd / Bv) * X ≤ -10 * X := by nlinarith
    linarith
  · have e1 : 6 * M / Bv ≤ 6 / 150 * X + 6 * κ / Bv := by
      have e : 6 / 150 * X + 6 * κ / Bv = (6 / 150 * (Bv * X) + 6 * κ) / Bv := by
        field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by linarith) hB.le
    have e2 : -(1 + Bd / Bv) * X ≤ -(2 / 5) * X := by nlinarith
    linarith

/-- The drift of `X_x` in §13.3 at a node along a branch through the node:
`𝓛X_x ≤ −(7/20)X_x + 1/16`, from (13.17) [cl:fourth] with `θ = 1/64`. -/
private theorem hrm_nodeDrift {E γ Y sss sθ κ : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {p : (Site l → ℝ) × ℝ} {ν₀ : Site l → ℂ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    (hνp : ν p = ν₀) (hr : IsPositiveRoot (respHam p.1) E (remVar γ p.2) ν₀)
    (B : ℝ → ℝ) (hB : 0 < B p.2) (h25 : 2 / 5 ≤ 1 + deriv B p.2 / B p.2)
    (hph1 : p.2 ≤ sss - 1 → 9 ≤ deriv B p.2 / B p.2)
    (hθ : sθ ≤ sss - 1) (hκ : sss - 1 < p.2 → 6 * κ / B p.2 ≤ 3 / 64)
    (hinj : sθ ≤ p.2 → ∀ f : Site l → ℝ,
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
  have hM : ∑ i, d.mass i * d.D i x * ∑ k, d.P i k * d.D k x ≤
      B p.2 * fourthX E γ Y (fun _ => ν₀) B x p := by
    rw [← hsq]
    exact highRatioSteps_markov d.mass d.P hmass hP0 hrev hrow (fun i => d.D i x)
  refine hrm_drift_arith (κ := κ) hX0 hB hfour hM h25 ?_
  by_cases hs : p.2 ≤ sss - 1
  · exact Or.inl (hph1 hs)
  · refine Or.inr ⟨?_, hκ (by linarith)⟩
    have h := hinj (by linarith) (fun i => d.D i x)
    have e1 : ∑ i, d.mass i * |d.D i x| = 1 := by
      rw [← hward x]
      exact Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hD0 i x)]
    rw [e1, one_pow, mul_one, hsq] at h
    exact h

/-- The noise of a real function along the native diagonal: `∑_y (∂_{Z_y}F)² = ∑_y |n_yF|²/β`. -/
private theorem hrm_lin_sq (γ : ℝ) (F : (Site l → ℝ) × ℝ → ℝ) (p : (Site l → ℝ) × ℝ)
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
private theorem hrm_JX {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) {q : (Site l → ℝ) × ℝ}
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

/-- The masses of the data of §13 are nonnegative, and so is `J₀`. -/
private theorem hrm_J_nonneg {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y) (q : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : 0 ≤ (clData E γ Y q ν).J 0 := by
  have hm : ∀ b, 0 ≤ (clData E γ Y q ν).mass b := fun b => by
    simp only [RespData.mass, RespData.h, clData, remVar]
    positivity
  exact Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hm b) (pow_nonneg (by simp only [RespData.rho]; positivity) _))
      (sq_nonneg _)

/-- The masses of the data of §13 within `1 ± δ` of `c₀e^{−s}` once the field is within `η`
of `m/Y`, `3η ≤ δ`, `η ≤ 1`. -/
private theorem hrm_mass {E γ Y : ℝ} (hγ : 0 < γ) {m : ℂ} (hY : m.im = Y) (hY0 : 0 < Y)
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
private theorem hrm_grid (g : GridNodes n) :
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

end Grid


/-! ### Large `𝔪` -/

/-- `e^s ≤ Y^a` once `s ≤ a log Y`. -/
private theorem hrm_exp_le_rpow {Y a s : ℝ} (hY : 0 < Y) (h : s ≤ a * Real.log Y) :
    Real.exp s ≤ Y ^ a := by
  rw [Real.rpow_def_of_pos hY]
  exact Real.exp_le_exp.2 (by linarith)

/-- The first phase of the barrier: `10B_* ≤ 4KΛ^{−7/2}e^{−10s_{**}}`, `K = 𝔪/Y`, `Y ≤ Λ`. -/
private theorem hrm_N1 {u 𝔪 Y Bs sss : ℝ} (h𝔪 : 0 < 𝔪) (hu : 0 < u) (hY : 0 < Y) (hYu : Y ≤ u)
    (h : 10 * Bs * Real.exp (10 * sss) * (u ^ (9 / 2 : ℝ) / 𝔪) ≤ 4) :
    10 * Bs ≤ 4 * (𝔪 / Y) * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(10 * sss)) := by
  have hP : 0 < u ^ (7 / 2 : ℝ) := by positivity
  have hE : 0 < Real.exp (10 * sss) := Real.exp_pos _
  have e1 : u ^ (9 / 2 : ℝ) = u * u ^ (7 / 2 : ℝ) := by
    rw [show (9 / 2 : ℝ) = 1 + 7 / 2 by norm_num, Real.rpow_add hu, Real.rpow_one]
  rw [e1] at h
  rw [Real.rpow_neg hu.le, Real.exp_neg]
  have key : 10 * Bs = 10 * Bs * Real.exp (10 * sss) * (u * u ^ (7 / 2 : ℝ) / 𝔪) *
      (𝔪 / (Real.exp (10 * sss) * u * u ^ (7 / 2 : ℝ))) := by
    field_simp
  have hZ : 0 ≤ 𝔪 / (Real.exp (10 * sss) * u * u ^ (7 / 2 : ℝ)) := by positivity
  have hK : 𝔪 / u ≤ 𝔪 / Y := div_le_div_of_nonneg_left h𝔪.le hY hYu
  calc 10 * Bs ≤ 4 * (𝔪 / (Real.exp (10 * sss) * u * u ^ (7 / 2 : ℝ))) := by
        rw [key]; exact mul_le_mul_of_nonneg_right h hZ
    _ = 4 * (𝔪 / u) * (u ^ (7 / 2 : ℝ))⁻¹ * (Real.exp (10 * sss))⁻¹ := by
        field_simp
    _ ≤ 4 * (𝔪 / Y) * (u ^ (7 / 2 : ℝ))⁻¹ * (Real.exp (10 * sss))⁻¹ := by gcongr

/-- The second phase of the barrier: `128𝔪^{.6} ≤ 4KΛ^{−7/2}e^{−10}Λ^{−6/5}`. -/
private theorem hrm_N2 {u 𝔪 Y : ℝ} (h𝔪 : 0 < 𝔪) (hu : 0 < u) (hY : 0 < Y) (hYu : Y ≤ u)
    (h : 32 * Real.exp 10 * (u ^ (57 / 10 : ℝ) / 𝔪 ^ (2 / 5 : ℝ)) ≤ 1) :
    128 * 𝔪 ^ (0.6 : ℝ) ≤
      4 * (𝔪 / Y) * u ^ (-(7 / 2 : ℝ)) * (Real.exp (-10) * u ^ (-(6 / 5 : ℝ))) := by
  have hm1 : 𝔪 = 𝔪 ^ (0.6 : ℝ) * 𝔪 ^ (2 / 5 : ℝ) := by
    rw [← Real.rpow_add h𝔪]; norm_num
  have hu1 : u * u ^ (7 / 2 : ℝ) * u ^ (6 / 5 : ℝ) = u ^ (57 / 10 : ℝ) := by
    rw [show (57 / 10 : ℝ) = 1 + 7 / 2 + 6 / 5 by norm_num, Real.rpow_add hu, Real.rpow_add hu,
      Real.rpow_one]
  have hA : 0 < 𝔪 ^ (0.6 : ℝ) := by positivity
  have hB : 0 < 𝔪 ^ (2 / 5 : ℝ) := by positivity
  have hC : 0 < u ^ (57 / 10 : ℝ) := by positivity
  have hK : 𝔪 / u ≤ 𝔪 / Y := div_le_div_of_nonneg_left h𝔪.le hY hYu
  have key : 128 * 𝔪 ^ (0.6 : ℝ) = 32 * Real.exp 10 * (u ^ (57 / 10 : ℝ) / 𝔪 ^ (2 / 5 : ℝ)) *
      (4 * (𝔪 ^ (0.6 : ℝ) * 𝔪 ^ (2 / 5 : ℝ)) * Real.exp (-10) / u ^ (57 / 10 : ℝ)) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [key]
  calc _ ≤ 1 * (4 * (𝔪 ^ (0.6 : ℝ) * 𝔪 ^ (2 / 5 : ℝ)) * Real.exp (-10) / u ^ (57 / 10 : ℝ)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = 4 * (𝔪 / u) * u ^ (-(7 / 2 : ℝ)) * (Real.exp (-10) * u ^ (-(6 / 5 : ℝ))) := by
        rw [← hm1, ← hu1, Real.rpow_neg hu.le, Real.rpow_neg hu.le]
        field_simp
    _ ≤ _ := by gcongr

/-- The start: `C(1 + log Λ)/Λ⁴ ≤ (1/64)·4Λ^{−7/2}e^{−10s_{**}}`. -/
private theorem hrm_N3 {u L CF sss : ℝ} (hu : 0 < u)
    (h : 16 * CF * Real.exp (10 * sss) * ((1 + L) * u ^ (-(1 / 2 : ℝ))) ≤ 1) :
    CF * (1 + L) / u ^ 4 ≤ 1 / 64 * (4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(10 * sss))) := by
  have e : u ^ 4 = u ^ (1 / 2 : ℝ) * u ^ (7 / 2 : ℝ) := by
    rw [← Real.rpow_add hu, show (1 / 2 + 7 / 2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hA : 0 < u ^ (1 / 2 : ℝ) := by positivity
  have hB : 0 < u ^ (7 / 2 : ℝ) := by positivity
  rw [Real.rpow_neg hu.le] at h
  rw [e, Real.rpow_neg hu.le, Real.exp_neg]
  have key : CF * (1 + L) / (u ^ (1 / 2 : ℝ) * u ^ (7 / 2 : ℝ)) =
      16 * CF * Real.exp (10 * sss) * ((1 + L) * (u ^ (1 / 2 : ℝ))⁻¹) *
        (1 / 64 * (4 * (u ^ (7 / 2 : ℝ))⁻¹ * (Real.exp (10 * sss))⁻¹)) := by
    field_simp
    ring
  rw [key]
  calc _ ≤ 1 * (1 / 64 * (4 * (u ^ (7 / 2 : ℝ))⁻¹ * (Real.exp (10 * sss))⁻¹)) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := one_mul _

/-- The smallness of (13.17) [cl:fourth]: `(1 + Λ)(B_*/K + 8Λ^{−7/2})^{1/3} ≤ δ`. -/
private theorem hrm_N4 {u 𝔪 Y Bs δ : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ u) (hY : 0 < Y)
    (hYu : Y ≤ u) (hBs : 0 ≤ Bs) (hδ : 0 < δ)
    (h1 : 16 * Bs * (u ^ (4 : ℝ) / 𝔪) ≤ δ ^ 3) (h2 : 128 * u ^ (-(1 / 2 : ℝ)) ≤ δ ^ 3) :
    (1 + u) * (Bs / (𝔪 / Y) + 8 * u ^ (-(7 / 2 : ℝ))) ^ (1 / 3 : ℝ) ≤ δ := by
  have hu : 0 < u := by linarith
  set z := Bs / (𝔪 / Y) + 8 * u ^ (-(7 / 2 : ℝ)) with hz
  have hz0 : 0 ≤ z := by positivity
  have h3 : (1 + u) ^ 3 * z ≤ δ ^ 3 := by
    have hc : (1 + u) ^ 3 ≤ 8 * u ^ (3 : ℝ) := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 + u)
        (by linarith : 1 + u ≤ 2 * u) 3]
    have e1 : 8 * u ^ (3 : ℝ) * (Bs / (𝔪 / Y)) ≤ 8 * Bs * (u ^ (4 : ℝ) / 𝔪) := by
      have e : u ^ (4 : ℝ) = u ^ (3 : ℝ) * u := by
        rw [show (4 : ℝ) = 3 + 1 by norm_num, Real.rpow_add hu, Real.rpow_one]
      rw [e, div_div_eq_mul_div]
      have : 0 ≤ u ^ (3 : ℝ) := by positivity
      have h' : 8 * u ^ (3 : ℝ) * (Bs * Y / 𝔪) ≤ 8 * u ^ (3 : ℝ) * (Bs * u / 𝔪) := by
        gcongr
      calc _ ≤ 8 * u ^ (3 : ℝ) * (Bs * u / 𝔪) := h'
        _ = _ := by ring
    have e2 : 8 * u ^ (3 : ℝ) * (8 * u ^ (-(7 / 2 : ℝ))) = 64 * u ^ (-(1 / 2 : ℝ)) := by
      rw [show (64 : ℝ) * u ^ (-(1 / 2 : ℝ)) = 64 * (u ^ (3 : ℝ) * u ^ (-(7 / 2 : ℝ))) by
        rw [← Real.rpow_add hu]; norm_num]
      ring
    calc (1 + u) ^ 3 * z ≤ 8 * u ^ (3 : ℝ) * z := mul_le_mul_of_nonneg_right hc hz0
      _ = 8 * u ^ (3 : ℝ) * (Bs / (𝔪 / Y)) + 8 * u ^ (3 : ℝ) * (8 * u ^ (-(7 / 2 : ℝ))) := by
          rw [hz]; ring
      _ ≤ δ ^ 3 := by rw [e2]; linarith
  have e3 : (1 + u) * z ^ (1 / 3 : ℝ) = ((1 + u) ^ 3 * z) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by positivity) hz0, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by linarith) (by norm_num)]
  rw [e3]
  calc _ ≤ (δ ^ 3) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    _ = δ := by
        rw [show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
          Real.pow_rpow_inv_natCast hδ.le (by norm_num)]

/-- `e < 2.72`. -/
private theorem hrm_e_le {x : ℝ} (hx : x ≤ 1) : Real.exp x ≤ 2.72 :=
  (Real.exp_le_exp.2 hx).trans (Real.exp_one_lt_d9.le.trans (by norm_num))

/-- The envelope of (13.4) in the early range: `B_*/(2K) + 4Λ^{−7/2}e^{−3(s−s_{**})/5} ≤
2e^{−s}/Y²` for `0 ≤ s ≤ 3 log Y`. -/
private theorem hrm_N5a {u 𝔪 Y Bs sss s : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ u) (hY1 : 1 ≤ Y)
    (hYu : Y ≤ u) (hBs : 0 ≤ Bs) (h1 : Bs * u ^ 6 ≤ 𝔪)
    (h2 : 4 * Real.exp (3 * sss / 5) * u ^ (-(3 / 10 : ℝ)) ≤ 1) (hs : s ≤ 3 * Real.log Y) :
    Bs / (𝔪 / Y) / 2 + 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)) ≤
      2 * Real.exp (-s) / Y ^ 2 := by
  have hu : 0 < u := by linarith
  have hY0 : 0 < Y := by linarith
  have hes : Real.exp s ≤ Y ^ 3 := by
    have := hrm_exp_le_rpow (a := ((3 : ℕ) : ℝ)) (s := s) hY0 (by push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  have hes' : (Y ^ 3)⁻¹ ≤ Real.exp (-s) := by
    rw [Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos _) hes
  have t1 : Bs / (𝔪 / Y) / 2 ≤ Real.exp (-s) / Y ^ 2 := by
    have hY6 : Bs * Y ^ 6 ≤ 𝔪 :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hY0.le hYu 6) hBs).trans h1
    calc Bs / (𝔪 / Y) / 2 ≤ (Y ^ 3)⁻¹ / Y ^ 2 := by
          rw [div_div_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have e : Bs * Y * Y ^ 2 * Y ^ 3 = Bs * Y ^ 6 := by ring
          field_simp
          nlinarith [hY6, h𝔪]
      _ ≤ _ := div_le_div_of_nonneg_right hes' (by positivity)
  have t2 : 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)) ≤
      Real.exp (-s) / Y ^ 2 := by
    have he : Real.exp (-(3 * (s - sss) / 5)) =
        Real.exp (3 * sss / 5) * Real.exp (2 / 5 * s) * Real.exp (-s) := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    have h25 : Real.exp (2 / 5 * s) ≤ Y ^ (6 / 5 : ℝ) := hrm_exp_le_rpow hY0 (by linarith)
    have hY16 : Y ^ (2 : ℝ) * Y ^ (6 / 5 : ℝ) ≤ u ^ (16 / 5 : ℝ) := by
      rw [← Real.rpow_add hY0]; norm_num
      exact Real.rpow_le_rpow hY0.le hYu (by norm_num)
    have hu16 : u ^ (-(7 / 2 : ℝ)) * u ^ (16 / 5 : ℝ) = u ^ (-(3 / 10 : ℝ)) := by
      rw [← Real.rpow_add hu]; norm_num
    rw [he]
    have hY2 : (0 : ℝ) < Y ^ 2 := by positivity
    rw [le_div_iff₀ hY2]
    have hY2' : Y ^ 2 = Y ^ (2 : ℝ) := by rw [Real.rpow_two]
    rw [hY2']
    have hA : 0 ≤ 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (3 * sss / 5) := by positivity
    calc 4 * u ^ (-(7 / 2 : ℝ)) * (Real.exp (3 * sss / 5) * Real.exp (2 / 5 * s) *
          Real.exp (-s)) * Y ^ (2 : ℝ) =
          4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (3 * sss / 5) * Real.exp (-s) *
            (Y ^ (2 : ℝ) * Real.exp (2 / 5 * s)) := by ring
      _ ≤ 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (3 * sss / 5) * Real.exp (-s) *
            (Y ^ (2 : ℝ) * Y ^ (6 / 5 : ℝ)) := by gcongr
      _ ≤ 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (3 * sss / 5) * Real.exp (-s) *
            u ^ (16 / 5 : ℝ) := by gcongr
      _ = 4 * Real.exp (3 * sss / 5) * (u ^ (-(7 / 2 : ℝ)) * u ^ (16 / 5 : ℝ)) *
            Real.exp (-s) := by ring
      _ ≤ 1 * Real.exp (-s) := by
            rw [hu16]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = Real.exp (-s) := one_mul _
  have e2 : 2 * Real.exp (-s) / Y ^ 2 = Real.exp (-s) / Y ^ 2 + Real.exp (-s) / Y ^ 2 := by ring
  linarith

/-- The bound `b ≤ Y^{−1/2}(1 + log Y)⁶e^{−.02s}` of (13.4) in the early range through
(13.9) [cl:basic]. -/
private theorem hrm_N5b {u 𝔪 Y Bs sss s Cb : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ u) (hY1 : 1 ≤ Y)
    (hYu : Y ≤ u) (hBs : 0 ≤ Bs) (h3 : 4 * Cb ^ 2 * Bs * u ^ 7 ≤ 𝔪)
    (h4 : 32 * Cb ^ 2 * Real.exp (3 * sss / 5) * u ^ (-(1 / 2 : ℝ)) ≤ 1) (hs0 : 0 ≤ s)
    (hs : s ≤ 3 * Real.log Y) :
    Cb * (1 + u) * (Bs / (𝔪 / Y) / 2 + 4 * u ^ (-(7 / 2 : ℝ)) *
      Real.exp (-(3 * (s - sss) / 5))) ^ (1 / 2 : ℝ) ≤
      Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 : ℝ) * s) := by
  have hu : 0 < u := by linarith
  have hY0 : 0 < Y := by linarith
  set G := Bs / (𝔪 / Y) / 2 + 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)) with hG
  have hG0 : 0 ≤ G := by positivity
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hes : Real.exp s ≤ Y ^ 3 := by
    have := hrm_exp_le_rpow (a := ((3 : ℕ) : ℝ)) (s := s) hY0 (by push_cast; linarith)
    rwa [Real.rpow_natCast] at this
  -- the square of the right side
  have hR : Y⁻¹ * Real.exp (-(0.04 : ℝ) * s) ≤
      (Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 : ℝ) * s)) ^ 2 := by
    have e1 : (Y ^ (-(1 / 2 : ℝ))) ^ 2 = Y⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num [Real.rpow_neg_one]
    have e2 : (Real.exp (-(0.02 : ℝ) * s)) ^ 2 = Real.exp (-(0.04 : ℝ) * s) := by
      rw [sq, ← Real.exp_add]; ring_nf
    have h6 : 1 ≤ ((1 + Real.log Y) ^ 6) ^ 2 := one_le_pow₀ (one_le_pow₀ (by linarith))
    rw [mul_pow, mul_pow, e1, e2]
    have : 0 ≤ Y⁻¹ * Real.exp (-(0.04 : ℝ) * s) := by positivity
    nlinarith
  -- the square of the left side
  have hL : (Cb * (1 + u) * G ^ (1 / 2 : ℝ)) ^ 2 ≤ Y⁻¹ * Real.exp (-(0.04 : ℝ) * s) := by
    have e1 : (G ^ (1 / 2 : ℝ)) ^ 2 = G := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hG0]
    rw [mul_pow, e1]
    have hc : (Cb * (1 + u)) ^ 2 ≤ 4 * Cb ^ 2 * u ^ 2 := by
      have h2u : (1 + u) ^ 2 ≤ (2 * u) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      calc (Cb * (1 + u)) ^ 2 = Cb ^ 2 * (1 + u) ^ 2 := by ring
        _ ≤ Cb ^ 2 * (2 * u) ^ 2 := by gcongr
        _ = _ := by ring
    have hE1 : Real.exp (-s) ≤ Real.exp (-(0.04 : ℝ) * s) := Real.exp_le_exp.2 (by nlinarith)
    have hE2 : (Y ^ 3)⁻¹ ≤ Real.exp (-s) := by
      rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) hes
    have t1 : 4 * Cb ^ 2 * u ^ 2 * (Bs / (𝔪 / Y) / 2) ≤
        Y⁻¹ * Real.exp (-(0.04 : ℝ) * s) / 2 := by
      have hY5 : Y ^ 5 ≤ u ^ 5 := pow_le_pow_left₀ hY0.le hYu 5
      have hk : 4 * Cb ^ 2 * Bs * Y ^ 5 * u ^ 2 ≤ 𝔪 := by
        have := mul_le_mul_of_nonneg_left hY5 (by positivity : 0 ≤ 4 * Cb ^ 2 * Bs * u ^ 2)
        nlinarith
      calc 4 * Cb ^ 2 * u ^ 2 * (Bs / (𝔪 / Y) / 2) ≤ Y⁻¹ * (Y ^ 3)⁻¹ / 2 := by
            rw [div_div_eq_mul_div]
            field_simp
            nlinarith [hk]
        _ ≤ _ := by gcongr; exact hE2.trans hE1
    have t2 : 4 * Cb ^ 2 * u ^ 2 * (4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5))) ≤
        Y⁻¹ * Real.exp (-(0.04 : ℝ) * s) / 2 := by
      have he : Real.exp (-(3 * (s - sss) / 5)) =
          Real.exp (3 * sss / 5) * Real.exp (-(0.56 : ℝ) * s) * Real.exp (-(0.04 : ℝ) * s) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      have h56 : Real.exp (-(0.56 : ℝ) * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have hu2 : u ^ 2 * u ^ (-(7 / 2 : ℝ)) = u ^ (-(1 / 2 : ℝ)) * u⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hu, ← Real.rpow_neg_one, ← Real.rpow_add hu]
        norm_num
      have hYu' : u⁻¹ ≤ Y⁻¹ := inv_anti₀ hY0 hYu
      rw [he]
      have hP : 0 ≤ Real.exp (-(0.04 : ℝ) * s) := (Real.exp_pos _).le
      calc 4 * Cb ^ 2 * u ^ 2 * (4 * u ^ (-(7 / 2 : ℝ)) * (Real.exp (3 * sss / 5) *
            Real.exp (-(0.56 : ℝ) * s) * Real.exp (-(0.04 : ℝ) * s))) =
            (32 * Cb ^ 2 * Real.exp (3 * sss / 5) * u ^ (-(1 / 2 : ℝ))) / 2 * u⁻¹ *
              Real.exp (-(0.56 : ℝ) * s) * Real.exp (-(0.04 : ℝ) * s) := by
            linear_combination (16 * Cb ^ 2 * Real.exp (3 * sss / 5) *
              Real.exp (-(0.56 : ℝ) * s) * Real.exp (-(0.04 : ℝ) * s)) * hu2
        _ ≤ 1 / 2 * Y⁻¹ * 1 * Real.exp (-(0.04 : ℝ) * s) := by
            gcongr
        _ = _ := by ring
    have hsplit : G = Bs / (𝔪 / Y) / 2 + 4 * u ^ (-(7 / 2 : ℝ)) *
        Real.exp (-(3 * (s - sss) / 5)) := hG
    calc (Cb * (1 + u)) ^ 2 * G ≤ 4 * Cb ^ 2 * u ^ 2 * G := mul_le_mul_of_nonneg_right hc hG0
      _ = 4 * Cb ^ 2 * u ^ 2 * (Bs / (𝔪 / Y) / 2) + 4 * Cb ^ 2 * u ^ 2 *
          (4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5))) := by rw [hsplit]; ring
      _ ≤ _ := by linarith
  have hb0 : 0 ≤ Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 : ℝ) * s) := by
    positivity
  exact le_of_pow_le_pow_left₀ (by norm_num) hb0 (hL.trans hR)

/-- The envelope near `s₁`: `B_*/(2K) + 4Λ^{−7/2}e^{−3(s−s_{**})/5} ≤ 15e^{3s_{**}/5}Y^{−5.3}`
for `s ≥ s₁ − 1`. -/
private theorem hrm_N5c {u 𝔪 Y Bs sss s : ℝ} (h𝔪 : 0 < 𝔪) (hY1 : 1 ≤ Y) (hYu : Y ≤ u)
    (hBs : 0 ≤ Bs) (hsss : 0 ≤ sss) (h5 : Bs * u ^ 7 ≤ 𝔪) (hs : 3 * Real.log Y - 1 ≤ s) :
    Bs / (𝔪 / Y) / 2 + 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)) ≤
      15 * Real.exp (3 * sss / 5) * Y ^ (-(5.3 : ℝ)) := by
  have hY0 : 0 < Y := by linarith
  have hu : 0 < u := by linarith
  have hE1 : 1 ≤ Real.exp (3 * sss / 5) := Real.one_le_exp (by positivity)
  have hP : 0 < Y ^ (-(5.3 : ℝ)) := by positivity
  have t1 : Bs / (𝔪 / Y) / 2 ≤ Real.exp (3 * sss / 5) * Y ^ (-(5.3 : ℝ)) := by
    have hY7 : Y * Y ^ (5.3 : ℝ) ≤ u ^ 7 := by
      calc Y * Y ^ (5.3 : ℝ) = Y ^ (6.3 : ℝ) := by
            rw [show (6.3 : ℝ) = 1 + 5.3 by norm_num, Real.rpow_add hY0, Real.rpow_one]
        _ ≤ Y ^ (7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
        _ ≤ u ^ (7 : ℝ) := Real.rpow_le_rpow hY0.le hYu (by norm_num)
        _ = u ^ 7 := by rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hk : Bs * Y * Y ^ (5.3 : ℝ) ≤ 𝔪 := by
      have := mul_le_mul_of_nonneg_left hY7 hBs
      nlinarith
    have hQ : 0 < Y ^ (5.3 : ℝ) := by positivity
    calc Bs / (𝔪 / Y) / 2 ≤ Y ^ (-(5.3 : ℝ)) := by
          rw [Real.rpow_neg hY0.le, div_div_eq_mul_div, div_div,
            div_le_iff₀ (by positivity)]
          field_simp
          nlinarith
      _ ≤ _ := le_mul_of_one_le_left hP.le hE1
  have t2 : 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)) ≤
      11 * Real.exp (3 * sss / 5) * Y ^ (-(5.3 : ℝ)) := by
    have hu7 : u ^ (-(7 / 2 : ℝ)) ≤ Y ^ (-(7 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hY0 hYu (by norm_num)
    have he : Real.exp (-(3 * (s - sss) / 5)) ≤
        Real.exp (3 * sss / 5) * (Real.exp (3 / 5) * Y ^ (-(9 / 5 : ℝ))) := by
      rw [Real.rpow_def_of_pos hY0, ← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hY53 : Y ^ (-(7 / 2 : ℝ)) * Y ^ (-(9 / 5 : ℝ)) = Y ^ (-(5.3 : ℝ)) := by
      rw [← Real.rpow_add hY0]; norm_num
    have h35 : Real.exp (3 / 5) ≤ 2.72 := hrm_e_le (by norm_num)
    calc 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)) ≤
          4 * Y ^ (-(7 / 2 : ℝ)) * (Real.exp (3 * sss / 5) * (Real.exp (3 / 5) *
            Y ^ (-(9 / 5 : ℝ)))) := by gcongr
      _ = 4 * Real.exp (3 / 5) * Real.exp (3 * sss / 5) *
            (Y ^ (-(7 / 2 : ℝ)) * Y ^ (-(9 / 5 : ℝ))) := by ring
      _ ≤ 11 * Real.exp (3 * sss / 5) * (Y ^ (-(7 / 2 : ℝ)) * Y ^ (-(9 / 5 : ℝ))) := by
            gcongr; linarith
      _ = _ := by rw [hY53]
  have : 0 ≤ Real.exp (3 * sss / 5) * Y ^ (-(5.3 : ℝ)) := by positivity
  linarith

/-- `u^a u^b = u^c` for `a + b = c`, `u > 0`. -/
private theorem hrm_rp {u : ℝ} (hu : 0 < u) {a b c : ℝ} (h : a + b = c) :
    u ^ a * u ^ b = u ^ c := by
  rw [← Real.rpow_add hu, h]

/-- `u·u^a = u^{1+a}`, `u > 0`. -/
private theorem hrm_rp1 {u : ℝ} (hu : 0 < u) (a : ℝ) : u * u ^ a = u ^ (1 + a) := by
  rw [Real.rpow_add hu, Real.rpow_one]

/-- `log Y ≤ Y`, and `0 ≤ log Y` for `Y ≥ 1`. -/
private theorem hrm_logY {Y : ℝ} (hY1 : 1 ≤ Y) : 0 ≤ Real.log Y ∧ Real.log Y ≤ Y :=
  ⟨Real.log_nonneg hY1, (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩

/-- `(4x^{−7/2})^{1/2} = 2x^{−7/4}`. -/
private theorem hrm_half {u : ℝ} (hu : 0 < u) :
    (8 * u ^ (-(7 / 2 : ℝ)) / 2) ^ (1 / 2 : ℝ) = 2 * u ^ (-(7 / 4 : ℝ)) := by
  rw [← Real.sqrt_eq_rpow]
  have e : 8 * u ^ (-(7 / 2 : ℝ)) / 2 = (2 * u ^ (-(7 / 4 : ℝ))) ^ 2 := by
    rw [mul_pow, sq (u ^ _), hrm_rp hu (by norm_num : -(7 / 4 : ℝ) + -(7 / 4) = -(7 / 2))]
    ring
  rw [e, Real.sqrt_sq (by positivity)]

/-- The smallness of `Δ = d_M + √((b_M + 𝔪^{−1/3})Λ)` with `d_M = C_dΛ^{−3/4}`,
`b_M = 100Λ^{−7/3}`. -/
private theorem hrm_Δ {u 𝔪 Cd ε : ℝ} (h𝔪 : 0 < 𝔪) (hu : 1 ≤ u) (hε : 0 < ε)
    (h1 : Cd * u ^ (-(3 / 4 : ℝ)) ≤ ε / 2) (h2 : 100 * u ^ (-(4 / 3 : ℝ)) ≤ ε ^ 2 / 8)
    (h3 : 1 * (u ^ (1 : ℝ) / 𝔪 ^ (1 / 3 : ℝ)) ≤ ε ^ 2 / 8) :
    Cd * u ^ (-(3 / 4 : ℝ)) +
      Real.sqrt ((100 * u ^ (-(7 / 3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * u) ≤ ε := by
  have hu0 : 0 < u := by linarith
  have e1 : (100 * u ^ (-(7 / 3 : ℝ)) + 𝔪 ^ (-(1 / 3 : ℝ))) * u =
      100 * (u ^ (-(7 / 3 : ℝ)) * u ^ (1 : ℝ)) + u ^ (1 : ℝ) / 𝔪 ^ (1 / 3 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_neg h𝔪.le]
    ring
  rw [e1, hrm_rp hu0 (by norm_num : -(7 / 3 : ℝ) + 1 = -(4 / 3))]
  have h4 : Real.sqrt (100 * u ^ (-(4 / 3 : ℝ)) + u ^ (1 : ℝ) / 𝔪 ^ (1 / 3 : ℝ)) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    linarith
  linarith

/-- The tolerance `d_M = 100C_bΛ^{−3/4}` dominates the first sum of (13.7) [cl:integrals]
through the Riemann sum of `(B/2K)^{1/2}`. -/
private theorem hrm_dM {u 𝔪 Y Bs Cb : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ u) (hY1 : 1 ≤ Y)
    (hYu : Y ≤ u) (hBs : 0 ≤ Bs) (hCb : 0 ≤ Cb) (h : Bs * (u ^ (13 / 2 : ℝ) / 𝔪) ≤ 1) :
    Cb * (1 + u) * (3 * Real.log Y * (Bs / (𝔪 / Y) / 2) ^ (1 / 2 : ℝ) +
      (8 * u ^ (-(7 / 2 : ℝ)) / 2) ^ (1 / 2 : ℝ) *
        (Real.exp (1 / 2 * (3 / 5)) * (1 / (1 / 2 * 10) + 1 / (1 / 2 * (3 / 5))))) ≤
      100 * Cb * u ^ (-(3 / 4 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < Y := by linarith
  obtain ⟨hL0, hLY⟩ := hrm_logY hY1
  have hX : Bs / (𝔪 / Y) / 2 ≤ u ^ (-(11 / 2 : ℝ)) := by
    have e : Bs / (𝔪 / Y) / 2 = Bs * Y / (2 * 𝔪) := by field_simp
    have e2 : u ^ (-(11 / 2 : ℝ)) * (Bs * (u ^ (13 / 2 : ℝ) / 𝔪)) = Bs * u / 𝔪 := by
      rw [show Bs * u / 𝔪 = Bs * (u ^ (-(11 / 2 : ℝ)) * u ^ (13 / 2 : ℝ)) / 𝔪 by
        rw [hrm_rp hu0 (by norm_num : -(11 / 2 : ℝ) + 13 / 2 = 1), Real.rpow_one]]
      ring
    have hP : 0 < u ^ (-(11 / 2 : ℝ)) := by positivity
    have h1 : Bs * u / 𝔪 ≤ u ^ (-(11 / 2 : ℝ)) := by
      rw [← e2]; exact mul_le_of_le_one_right hP.le h
    rw [e]
    calc Bs * Y / (2 * 𝔪) ≤ Bs * u / 𝔪 := by
          rw [div_le_div_iff₀ (by positivity) h𝔪]
          have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYu hBs) h𝔪.le
          have := mul_nonneg (mul_nonneg hBs hu0.le) h𝔪.le
          linarith
      _ ≤ _ := h1
  have hw : (Bs / (𝔪 / Y) / 2) ^ (1 / 2 : ℝ) ≤ u ^ (-(11 / 4 : ℝ)) := by
    calc _ ≤ (u ^ (-(11 / 2 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hX (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hu0.le]; norm_num
  have hc1 : Real.exp (1 / 2 * (3 / 5)) * (1 / (1 / 2 * 10) + 1 / (1 / 2 * (3 / 5))) ≤ 9.62 := by
    have := hrm_e_le (x := 1 / 2 * (3 / 5)) (by norm_num)
    norm_num at this ⊢
    nlinarith
  have hc0 : 0 ≤ Real.exp (1 / 2 * (3 / 5)) * (1 / (1 / 2 * 10) + 1 / (1 / 2 * (3 / 5))) := by
    positivity
  rw [hrm_half hu0]
  have hA : u * (u * u ^ (-(11 / 4 : ℝ))) = u ^ (-(3 / 4 : ℝ)) := by
    rw [hrm_rp1 hu0, hrm_rp1 hu0]; norm_num
  have hB : u * u ^ (-(7 / 4 : ℝ)) = u ^ (-(3 / 4 : ℝ)) := by
    rw [hrm_rp1 hu0]; norm_num
  have hw0 : 0 ≤ (Bs / (𝔪 / Y) / 2) ^ (1 / 2 : ℝ) := by positivity
  have hb0 : 0 ≤ u ^ (-(7 / 4 : ℝ)) := by positivity
  have hS : (1 + u) * (3 * Real.log Y * (Bs / (𝔪 / Y) / 2) ^ (1 / 2 : ℝ) +
      2 * u ^ (-(7 / 4 : ℝ)) *
        (Real.exp (1 / 2 * (3 / 5)) * (1 / (1 / 2 * 10) + 1 / (1 / 2 * (3 / 5))))) ≤
      100 * u ^ (-(3 / 4 : ℝ)) := by
    calc _ ≤ (2 * u) * (3 * u * u ^ (-(11 / 4 : ℝ)) + 2 * u ^ (-(7 / 4 : ℝ)) * 9.62) := by
          gcongr
          · linarith
          · linarith
      _ = 6 * (u * (u * u ^ (-(11 / 4 : ℝ)))) + 38.48 * (u * u ^ (-(7 / 4 : ℝ))) := by ring
      _ ≤ 100 * u ^ (-(3 / 4 : ℝ)) := by
          rw [hA, hB]
          have : 0 ≤ u ^ (-(3 / 4 : ℝ)) := by positivity
          linarith
  calc _ = Cb * ((1 + u) * (3 * Real.log Y * (Bs / (𝔪 / Y) / 2) ^ (1 / 2 : ℝ) +
      2 * u ^ (-(7 / 4 : ℝ)) *
        (Real.exp (1 / 2 * (3 / 5)) * (1 / (1 / 2 * 10) + 1 / (1 / 2 * (3 / 5)))))) := by ring
    _ ≤ Cb * (100 * u ^ (-(3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hS hCb
    _ = _ := by ring

/-- The tolerance `b_M = 100Λ^{−7/3}` dominates the second sum of (13.7) [cl:integrals]
through the Riemann sums of `(B/2K)^{2/3}` and `B/2K`. -/
private theorem hrm_bM {u 𝔪 Y Bs : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ u) (hY1 : 1 ≤ Y)
    (hYu : Y ≤ u) (hBs : 0 ≤ Bs) (h : Bs * u ^ 6 ≤ 𝔪) :
    3 * Real.log Y * (Bs / (𝔪 / Y) / 2) ^ (2 / 3 : ℝ) +
      (8 * u ^ (-(7 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) *
        (Real.exp (2 / 3 * (3 / 5)) * (1 / (2 / 3 * 10) + 1 / (2 / 3 * (3 / 5)))) +
      (3 * Real.log Y * (Bs / (𝔪 / Y) / 2) ^ (1 : ℝ) +
        (8 * u ^ (-(7 / 2 : ℝ)) / 2) ^ (1 : ℝ) *
          (Real.exp (1 * (3 / 5)) * (1 / (1 * 10) + 1 / (1 * (3 / 5))))) ≤
      100 * u ^ (-(7 / 3 : ℝ)) := by
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < Y := by linarith
  obtain ⟨hL0, hLY⟩ := hrm_logY hY1
  have hX0 : 0 ≤ Bs / (𝔪 / Y) / 2 := by positivity
  have hX : Bs / (𝔪 / Y) / 2 ≤ u ^ (-(5 : ℝ)) := by
    have e : Bs / (𝔪 / Y) / 2 = Bs * Y / (2 * 𝔪) := by field_simp
    rw [e, Real.rpow_neg hu0.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      div_le_iff₀ (by positivity)]
    have h5 : 0 < u ^ 5 := by positivity
    have e6 : u ^ 6 = u * u ^ 5 := by ring
    rw [e6] at h
    have : Bs * Y ≤ Bs * u := mul_le_mul_of_nonneg_left hYu hBs
    calc Bs * Y ≤ Bs * u := this
      _ = Bs * (u * u ^ 5) * (u ^ 5)⁻¹ := by field_simp
      _ ≤ 𝔪 * (u ^ 5)⁻¹ := by gcongr
      _ ≤ (u ^ 5)⁻¹ * (2 * 𝔪) := by nlinarith [inv_pos.2 h5]
  have hP : ∀ a : ℝ, 0 ≤ u ^ a := fun a => (Real.rpow_pos_of_pos hu0 a).le
  have hX23 : (Bs / (𝔪 / Y) / 2) ^ (2 / 3 : ℝ) ≤ u ^ (-(10 / 3 : ℝ)) := by
    calc _ ≤ (u ^ (-(5 : ℝ))) ^ (2 / 3 : ℝ) := Real.rpow_le_rpow hX0 hX (by norm_num)
      _ = _ := by rw [← Real.rpow_mul hu0.le]; norm_num
  have hX1 : (Bs / (𝔪 / Y) / 2) ^ (1 : ℝ) ≤ u ^ (-(10 / 3 : ℝ)) := by
    rw [Real.rpow_one]
    exact hX.trans (Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num))
  have hT1 : 3 * Real.log Y * u ^ (-(10 / 3 : ℝ)) ≤ 3 * u ^ (-(7 / 3 : ℝ)) := by
    have e : u ^ (-(7 / 3 : ℝ)) = u * u ^ (-(10 / 3 : ℝ)) := by
      rw [hrm_rp1 hu0]; norm_num
    rw [e]
    have := hP (-(10 / 3 : ℝ))
    nlinarith
  have h4 : (8 * u ^ (-(7 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) ≤ 4 * u ^ (-(7 / 3 : ℝ)) := by
    rw [show 8 * u ^ (-(7 / 2 : ℝ)) / 2 = 4 * u ^ (-(7 / 2 : ℝ)) by ring,
      Real.mul_rpow (by norm_num) (hP _), ← Real.rpow_mul hu0.le]
    have h44 : (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 := by
      calc (4 : ℝ) ^ (2 / 3 : ℝ) ≤ 4 ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 4 := Real.rpow_one 4
    have e : -(7 / 2 : ℝ) * (2 / 3) = -(7 / 3) := by norm_num
    rw [e]
    exact mul_le_mul_of_nonneg_right h44 (hP _)
  have h5 : (8 * u ^ (-(7 / 2 : ℝ)) / 2) ^ (1 : ℝ) ≤ 4 * u ^ (-(7 / 3 : ℝ)) := by
    rw [Real.rpow_one]
    have := Real.rpow_le_rpow_of_exponent_le hu1 (by norm_num : -(7 / 2 : ℝ) ≤ -(7 / 3))
    linarith
  have hc2 : Real.exp (2 / 3 * (3 / 5)) * (1 / (2 / 3 * 10) + 1 / (2 / 3 * (3 / 5))) ≤ 7.21 := by
    have := hrm_e_le (x := 2 / 3 * (3 / 5)) (by norm_num)
    norm_num at this ⊢
    nlinarith
  have hc3 : Real.exp (1 * (3 / 5)) * (1 / (1 * 10) + 1 / (1 * (3 / 5))) ≤ 4.81 := by
    have := hrm_e_le (x := 1 * (3 / 5)) (by norm_num)
    norm_num at this ⊢
    nlinarith
  have hc2' : 0 ≤ Real.exp (2 / 3 * (3 / 5)) * (1 / (2 / 3 * 10) + 1 / (2 / 3 * (3 / 5))) := by
    positivity
  have hc3' : 0 ≤ Real.exp (1 * (3 / 5)) * (1 / (1 * 10) + 1 / (1 * (3 / 5))) := by positivity
  have t1 := mul_le_mul_of_nonneg_left hX23 (by positivity : 0 ≤ 3 * Real.log Y)
  have t3 := mul_le_mul_of_nonneg_left hX1 (by positivity : 0 ≤ 3 * Real.log Y)
  have t2 := mul_le_mul h4 hc2 hc2' (by positivity)
  have t4 := mul_le_mul h5 hc3 hc3' (by positivity)
  have := hP (-(7 / 3 : ℝ))
  linarith

/-- The variance cap of the stopped first-order coefficient of `X_x` against
`(2C_L + D_* + 3)Λ`. -/
private theorem hrm_sig {u 𝔪 Y Bs C₄ CT M : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ u) (hY0 : 0 < Y)
    (hYu : Y ≤ u) (hBs : 0 ≤ Bs) (hC₄ : 0 < C₄) (hCT7 : CT ≤ 7) (hM : 0 < M)
    (h1 : (7168 * C₄ * M) ^ 3 * (Bs * (u ^ 7 / 𝔪)) ≤ 1)
    (h2 : 32768 * C₄ * M * u ^ (-(1 / 6 : ℝ)) ≤ 1) :
    512 * (C₄ * (CT * u * (Bs / (𝔪 / Y)) ^ (1 / 3 : ℝ) +
      (8 * u ^ (-(7 / 2 : ℝ))) ^ (1 / 3 : ℝ) *
        (Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5)))))) * M * u ≤
      1 := by
  have hu0 : 0 < u := by linarith
  set ε : ℝ := 1 / (7168 * C₄ * M) with hε
  have hε0 : 0 < ε := by positivity
  set x : ℝ := Bs / (𝔪 / Y) with hx
  have hx0 : 0 ≤ x := by positivity
  set q : ℝ := x ^ (1 / 3 : ℝ) with hq
  have hq0 : 0 ≤ q := by positivity
  have hq3 : q ^ 3 = x := by
    rw [hq, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num, Real.rpow_inv_natCast_pow hx0
      (by norm_num)]
  have hxu : x ≤ Bs * u / 𝔪 := by
    rw [hx, div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYu hBs) h𝔪.le
  have hcube : (u ^ 2 * q) ^ 3 ≤ ε ^ 3 := by
    have e1 : (u ^ 2 * q) ^ 3 = u ^ 6 * x := by rw [mul_pow, hq3]; ring
    have e2 : ε ^ 3 * ((7168 * C₄ * M) ^ 3 * (Bs * (u ^ 7 / 𝔪))) = Bs * (u ^ 7 / 𝔪) := by
      rw [hε]; field_simp
    rw [e1]
    calc u ^ 6 * x ≤ u ^ 6 * (Bs * u / 𝔪) := mul_le_mul_of_nonneg_left hxu (by positivity)
      _ = Bs * (u ^ 7 / 𝔪) := by ring
      _ ≤ ε ^ 3 := by
          rw [← e2]; exact mul_le_of_le_one_right (by positivity) h1
  have hq' : u ^ 2 * q ≤ ε := le_of_pow_le_pow_left₀ (by norm_num) hε0.le hcube
  have h8 : (8 * u ^ (-(7 / 2 : ℝ))) ^ (1 / 3 : ℝ) = 2 * u ^ (-(7 / 6 : ℝ)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hu0.le,
      show (8 : ℝ) = 2 ^ 3 by norm_num, show (1 / 3 : ℝ) = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (by norm_num) (by norm_num)]
    norm_num
  have hc : Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5))) ≤ 14.42 := by
    have := hrm_e_le (x := 1 / 3 * (3 / 5)) (by norm_num)
    norm_num at this ⊢
    nlinarith
  have hc0 : 0 ≤ Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5))) := by
    positivity
  have hu6 : u * u ^ (-(7 / 6 : ℝ)) = u ^ (-(1 / 6 : ℝ)) := by rw [hrm_rp1 hu0]; norm_num
  rw [h8]
  have e : 512 * (C₄ * (CT * u * q + 2 * u ^ (-(7 / 6 : ℝ)) *
      (Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5)))))) * M * u =
      512 * C₄ * M * CT * (u ^ 2 * q) + 1024 * C₄ * M *
        (Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5)))) *
          (u * u ^ (-(7 / 6 : ℝ))) := by ring
  rw [e, hu6]
  have t1 : 512 * C₄ * M * CT * (u ^ 2 * q) ≤ 1 / 2 := by
    calc 512 * C₄ * M * CT * (u ^ 2 * q) ≤ 512 * C₄ * M * 7 * ε := by gcongr
      _ = 1 / 2 := by rw [hε]; field_simp; norm_num
  have t2 : 1024 * C₄ * M *
      (Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5)))) *
        u ^ (-(1 / 6 : ℝ)) ≤ 1024 * C₄ * M * 14.42 * u ^ (-(1 / 6 : ℝ)) := by gcongr
  have : 0 ≤ C₄ * M * u ^ (-(1 / 6 : ℝ)) := by positivity
  nlinarith

/-- `e^{−3} ≤ 1/16`. -/
private theorem hrm_exp3 : Real.exp (-3) ≤ 1 / 16 := by
  have h := Real.exp_one_gt_d9
  have e : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [Real.exp_neg, e, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have h1 : (2.7 : ℝ) ≤ Real.exp 1 := by linarith
  have h2 : (2.7 : ℝ) * 2.7 ≤ Real.exp 1 * Real.exp 1 := mul_le_mul h1 h1 (by norm_num)
    (by positivity)
  have h3 : (2.7 : ℝ) * 2.7 * 2.7 ≤ Real.exp 1 * Real.exp 1 * Real.exp 1 :=
    mul_le_mul h2 h1 (by norm_num) (by positivity)
  linarith

/-- The Gaussian tail of the scalar maximal inequality at `r = 1/16` over the `V ≤ 𝔪^{2C_L}`
sites. -/
private theorem hrm_tail {𝔪 V σ2 CL DS : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ Real.log 𝔪) (hσ : 0 < σ2)
    (hV : V ≤ 𝔪 ^ (2 * CL))
    (h : 512 * σ2 * (2 * CL + DS + 3) * Real.log 𝔪 ≤ 1) :
    V * Real.exp (-(1 / 16) ^ 2 / (2 * Real.sqrt σ2 ^ 2)) ≤ 𝔪 ^ (-DS) / 16 := by
  rw [Real.sq_sqrt hσ.le]
  have h1 : (2 * CL + DS + 3) * Real.log 𝔪 ≤ (1 / 16) ^ 2 / (2 * σ2) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have h2 : Real.exp (-(1 / 16) ^ 2 / (2 * σ2)) ≤ Real.exp (-((2 * CL + DS + 3) * Real.log 𝔪)) :=
    Real.exp_le_exp.2 (by rw [neg_div]; linarith)
  have h3 : Real.exp (-(3 * Real.log 𝔪)) ≤ 1 / 16 :=
    (Real.exp_le_exp.2 (by linarith)).trans hrm_exp3
  have e : 𝔪 ^ (2 * CL) * Real.exp (-((2 * CL + DS + 3) * Real.log 𝔪)) =
      𝔪 ^ (-DS) * Real.exp (-(3 * Real.log 𝔪)) := by
    rw [Real.rpow_def_of_pos h𝔪, Real.rpow_def_of_pos h𝔪, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  calc V * Real.exp (-(1 / 16) ^ 2 / (2 * σ2)) ≤
        𝔪 ^ (2 * CL) * Real.exp (-((2 * CL + DS + 3) * Real.log 𝔪)) :=
        mul_le_mul hV h2 (by positivity) (by positivity)
    _ = 𝔪 ^ (-DS) * Real.exp (-(3 * Real.log 𝔪)) := e
    _ ≤ 𝔪 ^ (-DS) * (1 / 16) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `V^x ≤ 𝔪^{−D_*}/𝔪` for `x ≤ −1 − D_*` and `1 ≤ 𝔪 ≤ V`. -/
private theorem hrm_Vpow {V 𝔪 DS x : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hx : x ≤ -1 - DS) : V ^ x ≤ 𝔪 ^ (-DS) / 𝔪 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  calc V ^ x ≤ V ^ (-1 - DS) := Real.rpow_le_rpow_of_exponent_le (h𝔪1.trans hV) hx
    _ ≤ 𝔪 ^ (-1 - DS) := Real.rpow_le_rpow_of_nonpos h𝔪0 hV (by linarith)
    _ = 𝔪 ^ (-DS) / 𝔪 := by
        rw [sub_eq_add_neg, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv, mul_comm]

/-- The cubic remainders of the Taylor steps of `X_x`: `K_X t_c + K_X√δ_g C_TΛ ≤ 1/64`. -/
private theorem hrm_rem {V 𝔪 u κ A₁ Ag mesh CT : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hu1 : 1 ≤ u)
    (hκ : 0 ≤ κ) (hA : A₁ + 1 ≤ Ag / 2) (hmesh : mesh ≤ V ^ (-Ag))
    (hCT0 : 0 ≤ CT) (hCT : CT ≤ 7) (h : 512 * κ * (u / 𝔪) ≤ 1) :
    κ * V ^ A₁ * V ^ (-(A₁ + 1)) + κ * V ^ A₁ * (Real.sqrt mesh * (CT * u)) ≤ 1 / 64 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hsq : Real.sqrt mesh ≤ V ^ (-(A₁ + 1)) := by
    calc Real.sqrt mesh ≤ Real.sqrt (V ^ (-Ag)) := Real.sqrt_le_sqrt hmesh
      _ = V ^ (-Ag / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf
      _ ≤ V ^ (-(A₁ + 1)) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have e : V ^ A₁ * V ^ (-(A₁ + 1)) = V⁻¹ := by
    rw [hrm_rp hV0 (by ring : A₁ + -(A₁ + 1) = -1), Real.rpow_neg_one]
  have hVi : V⁻¹ ≤ 𝔪⁻¹ := inv_anti₀ h𝔪0 hV
  have hP : 0 ≤ V ^ A₁ := by positivity
  have hP' : 0 ≤ V ^ (-(A₁ + 1)) := by positivity
  calc κ * V ^ A₁ * V ^ (-(A₁ + 1)) + κ * V ^ A₁ * (Real.sqrt mesh * (CT * u)) ≤
        κ * V ^ A₁ * V ^ (-(A₁ + 1)) + κ * V ^ A₁ * (V ^ (-(A₁ + 1)) * (7 * u)) := by
        gcongr
    _ = κ * (V ^ A₁ * V ^ (-(A₁ + 1))) * (1 + 7 * u) := by ring
    _ ≤ κ * 𝔪⁻¹ * (1 + 7 * u) := by rw [e]; gcongr
    _ ≤ κ * 𝔪⁻¹ * (8 * u) := by
        gcongr
        linarith
    _ = 512 * κ * (u / 𝔪) / 64 := by field_simp; ring
    _ ≤ 1 / 64 := by linarith

/-- The chaos of the stopped second-order coefficients over the `V` sites at `r = 1/32`. -/
private theorem hrm_chB {V 𝔪 κ A₁ Ag DS S : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hAg : 6 + 2 * A₁ + DS ≤ Ag) (hS : S ≤ V ^ (-Ag))
    (h : 98304 * κ ^ 2 ≤ 𝔪) :
    V * (12 * V ^ 4 * (κ * V ^ A₁) ^ 2 * S / (1 / 32) ^ 2) ≤ 𝔪 ^ (-DS) / 8 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have e4 : V ^ 4 = V ^ (4 : ℝ) := (Real.rpow_ofNat V 4).symm
  have e2 : (V ^ A₁) ^ 2 = V ^ (A₁ * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]; norm_num
  have e : V * V ^ 4 * (V ^ A₁) ^ 2 * V ^ (-Ag) = V ^ (5 + 2 * A₁ - Ag) := by
    rw [e4, e2, hrm_rp1 hV0, hrm_rp hV0 rfl, hrm_rp hV0 rfl]
    congr 1
    ring
  have hX := hrm_Vpow h𝔪1 hV hDS (by linarith : 5 + 2 * A₁ - Ag ≤ -1 - DS)
  have hP : 0 ≤ V * V ^ 4 * (V ^ A₁) ^ 2 := by positivity
  have h1 : V * V ^ 4 * (V ^ A₁) ^ 2 * S ≤ 𝔪 ^ (-DS) / 𝔪 :=
    (mul_le_mul_of_nonneg_left hS hP).trans (e ▸ hX)
  have hk : 98304 * κ ^ 2 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  calc V * (12 * V ^ 4 * (κ * V ^ A₁) ^ 2 * S / (1 / 32) ^ 2) =
        12288 * κ ^ 2 * (V * V ^ 4 * (V ^ A₁) ^ 2 * S) := by ring
    _ ≤ 12288 * κ ^ 2 * (𝔪 ^ (-DS) / 𝔪) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 98304 * κ ^ 2 / 𝔪 * (𝔪 ^ (-DS) / 8) := by ring
    _ ≤ 1 * (𝔪 ^ (-DS) / 8) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := one_mul _

/-- The step ball of radius `r₁ = C₁^{−1}V^{−A₁}`. -/
private theorem hrm_ballB {V 𝔪 C₁ A₁ Ag DS S : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hC₁ : 0 < C₁) (hAg : 2 + 4 * A₁ + DS ≤ Ag) (hS : S ≤ V ^ (-Ag))
    (h : 4096 * C₁ ^ 4 ≤ 𝔪) :
    256 * V * S / (1 / C₁ * V ^ (-A₁)) ^ 4 ≤ 𝔪 ^ (-DS) / 16 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hPA : 0 < V ^ A₁ := by positivity
  have e : 256 * V * S / (1 / C₁ * V ^ (-A₁)) ^ 4 = 256 * C₁ ^ 4 * (V * (V ^ A₁) ^ 4 * S) := by
    rw [Real.rpow_neg hV0.le]
    field_simp
  have e4 : (V ^ A₁) ^ 4 = V ^ (A₁ * 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hV0.le]; norm_num
  have e' : V * (V ^ A₁) ^ 4 * V ^ (-Ag) = V ^ (1 + 4 * A₁ - Ag) := by
    rw [e4, hrm_rp1 hV0, hrm_rp hV0 rfl]
    congr 1
    ring
  have hX := hrm_Vpow h𝔪1 hV hDS (by linarith : 1 + 4 * A₁ - Ag ≤ -1 - DS)
  have h1 : V * (V ^ A₁) ^ 4 * S ≤ 𝔪 ^ (-DS) / 𝔪 :=
    (mul_le_mul_of_nonneg_left hS (by positivity)).trans (e' ▸ hX)
  have hk : 4096 * C₁ ^ 4 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  rw [e]
  calc 256 * C₁ ^ 4 * (V * (V ^ A₁) ^ 4 * S) ≤ 256 * C₁ ^ 4 * (𝔪 ^ (-DS) / 𝔪) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 4096 * C₁ ^ 4 / 𝔪 * (𝔪 ^ (-DS) / 16) := by ring
    _ ≤ 1 * (𝔪 ^ (-DS) / 16) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := one_mul _

/-- The mesh against the step ball: `δ_g ≤ r₁/2`. -/
private theorem hrm_ballMesh {V 𝔪 C₁ A₁ Ag mesh : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V)
    (hC₁ : 0 < C₁) (hAg : A₁ + 1 ≤ Ag) (hmesh : mesh ≤ V ^ (-Ag)) (h : 2 * C₁ ≤ 𝔪) :
    mesh ≤ 1 / C₁ * V ^ (-A₁) / 2 := by
  have hV0 : 0 < V := by linarith
  have h1 : V ^ (-Ag) ≤ V ^ (-A₁) * V⁻¹ := by
    rw [← Real.rpow_neg_one, hrm_rp hV0 rfl]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have h2 : V⁻¹ ≤ 1 / (2 * C₁) := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  calc mesh ≤ V ^ (-A₁) * V⁻¹ := hmesh.trans h1
    _ ≤ V ^ (-A₁) * (1 / (2 * C₁)) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

/-- The cubic sum of the steps at the level `t_c = V^{−(A₁+1)}`. -/
private theorem hrm_cubeB {V 𝔪 A₁ Ag DS S : ℝ} (h𝔪1 : 1 ≤ 𝔪) (hV : 𝔪 ≤ V) (hDS : 0 ≤ DS)
    (hAg : 6 + 2 * A₁ + 2 * DS ≤ Ag) (hS0 : 0 ≤ S) (hS : S ≤ V ^ (-(Ag / 2)))
    (h : 32 ≤ 𝔪) :
    2 * Real.sqrt (2 / Real.pi) * V * S / V ^ (-(A₁ + 1)) ≤ 𝔪 ^ (-DS) / 16 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hV0 : 0 < V := by linarith
  have hpi : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one Real.pi_pos]
    linarith [Real.pi_gt_three]
  have e : V * V ^ (-(Ag / 2)) / V ^ (-(A₁ + 1)) = V ^ (2 + A₁ - Ag / 2) := by
    rw [hrm_rp1 hV0, div_eq_mul_inv, ← Real.rpow_neg hV0.le, hrm_rp hV0 rfl]
    congr 1
    ring
  have hX := hrm_Vpow h𝔪1 hV hDS (by linarith : 2 + A₁ - Ag / 2 ≤ -1 - DS)
  have h1 : V * S / V ^ (-(A₁ + 1)) ≤ 𝔪 ^ (-DS) / 𝔪 := by
    refine le_trans ?_ (e ▸ hX)
    gcongr
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  have hk : 32 / 𝔪 ≤ 1 := (div_le_one h𝔪0).2 h
  have h0 : 0 ≤ V * S / V ^ (-(A₁ + 1)) := by positivity
  calc 2 * Real.sqrt (2 / Real.pi) * V * S / V ^ (-(A₁ + 1)) =
        2 * Real.sqrt (2 / Real.pi) * (V * S / V ^ (-(A₁ + 1))) := by ring
    _ ≤ 2 * 1 * (𝔪 ^ (-DS) / 𝔪) := by gcongr
    _ = 32 / 𝔪 * (𝔪 ^ (-DS) / 16) := by ring
    _ ≤ 1 * (𝔪 ^ (-DS) / 16) := mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := one_mul _

/-- `𝔪^{−(D_*+1)} ≤ 𝔪^{−D_*}/2` for `𝔪 ≥ 2`. -/
private theorem hrm_cmpB {𝔪 DS : ℝ} (h : 2 ≤ 𝔪) : 𝔪 ^ (-(DS + 1)) ≤ 𝔪 ^ (-DS) / 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one]
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  have : 𝔪⁻¹ ≤ 1 / 2 := by rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) h
  calc 𝔪 ^ (-DS) * 𝔪⁻¹ ≤ 𝔪 ^ (-DS) * (1 / 2) := mul_le_mul_of_nonneg_left this hM.le
    _ = _ := by ring

/-- The envelope of the barrier `B = B_* + 4KΛ^{−7/2}φ(s − s_{**})` through
`min(e^{10t}, e^{−3t/5}) ≤ φ(t) ≤ 2min(e^{10t}, e^{−3t/5})`. -/
private theorem hrm_Benv {Bs K u sss : ℝ} (hK : 0 < K) (hu : 0 < u)
    (hφ : ∀ t, min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))) ≤ hiPhi t ∧
      hiPhi t ≤ 2 * min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5)))) (s : ℝ) :
    Bs + 4 * K * u ^ (-(7 / 2 : ℝ)) *
        min (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5))) ≤
      hiBarrier Bs K u sss s ∧
    hiBarrier Bs K u sss s ≤ Bs + 8 * K * u ^ (-(7 / 2 : ℝ)) *
        min (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5))) := by
  have hA : 0 ≤ 4 * K * u ^ (-(7 / 2 : ℝ)) := by positivity
  obtain ⟨h1, h2⟩ := hφ (s - sss)
  unfold hiBarrier
  constructor
  · linarith [mul_le_mul_of_nonneg_left h1 hA]
  · have := mul_le_mul_of_nonneg_left h2 hA
    linarith

/-- The first phase of the barrier: `B'/B ≥ 9` on `[0, s_{**} − 1]`. -/
private theorem hrm_ph1 {Bs K u sss : ℝ} (hK : 0 < K) (hu : 0 < u) (hBs : 0 < Bs)
    (hφ : ∀ t, min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))) ≤ hiPhi t ∧
      hiPhi t ≤ 2 * min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))))
    (hB999 : ∀ s, s ≤ sss - 1 → 9.99 * (hiBarrier Bs K u sss s - Bs) ≤
      deriv (hiBarrier Bs K u sss) s)
    (hN1 : 10 * Bs ≤ 4 * K * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(10 * sss))) :
    ∀ s, 0 ≤ s → s ≤ sss - 1 →
      9 ≤ deriv (hiBarrier Bs K u sss) s / hiBarrier Bs K u sss s := by
  intro s hs0 hs1
  have hA : 0 ≤ 4 * K * u ^ (-(7 / 2 : ℝ)) := by positivity
  have hm : Real.exp (-(10 * sss)) ≤
      min (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5))) := by
    refine le_min (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
  have hB := (hrm_Benv (sss := sss) (Bs := Bs) hK hu hφ s).1
  have h11 : 11 * Bs ≤ hiBarrier Bs K u sss s := by
    have := mul_le_mul_of_nonneg_left hm hA
    linarith
  have hBpos : 0 < hiBarrier Bs K u sss s := by linarith
  rw [le_div_iff₀ hBpos]
  have := hB999 s hs1
  linarith

/-- The second phase of the barrier: `6θ_s/B ≤ 3/64` for `s > s_{**} − 1`, with
`θ_s = 𝔪^{0.6}` for `s ≤ 2 log log 𝔪` and `C_θ` after. -/
private theorem hrm_ph2 {Bs K 𝔪 sss Cθ : ℝ} (hK : 0 < K)
    (hu1 : 1 ≤ Real.log 𝔪) (hBs : 0 < Bs) (hsss : 0 ≤ sss) (hCθ : 128 * Cθ ≤ Bs)
    (hφ : ∀ t, min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))) ≤ hiPhi t ∧
      hiPhi t ≤ 2 * min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))))
    (hN2 : 128 * 𝔪 ^ (0.6 : ℝ) ≤ 4 * K * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) *
      (Real.exp (-10) * Real.log 𝔪 ^ (-(6 / 5 : ℝ)))) :
    ∀ s, sss - 1 < s → 6 * (if s ≤ 2 * Real.log (Real.log 𝔪) then 𝔪 ^ (0.6 : ℝ) else Cθ) /
      hiBarrier Bs K (Real.log 𝔪) sss s ≤ 3 / 64 := by
  intro s hs
  set u := Real.log 𝔪 with hu
  have hu0 : 0 < u := by linarith
  have hA : 0 ≤ 4 * K * u ^ (-(7 / 2 : ℝ)) := by positivity
  have hB := (hrm_Benv (sss := sss) (Bs := Bs) hK hu0 hφ s).1
  have hmin0 : 0 ≤ min (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5))) :=
    le_min (Real.exp_pos _).le (Real.exp_pos _).le
  have hBs' : Bs ≤ hiBarrier Bs K u sss s := by
    have := mul_nonneg hA hmin0
    linarith
  have hBpos : 0 < hiBarrier Bs K u sss s := by linarith
  rw [div_le_iff₀ hBpos]
  split_ifs with h
  · have hu6 : u ^ (-(6 / 5 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
    have hu6' : 0 ≤ u ^ (-(6 / 5 : ℝ)) := by positivity
    have hm : Real.exp (-10) * u ^ (-(6 / 5 : ℝ)) ≤
        min (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5))) := by
      refine le_min ?_ ?_
      · calc Real.exp (-10) * u ^ (-(6 / 5 : ℝ)) ≤ Real.exp (-10) * 1 :=
              mul_le_mul_of_nonneg_left hu6 (Real.exp_pos _).le
          _ ≤ _ := by rw [mul_one]; exact Real.exp_le_exp.2 (by linarith)
      · have e : u ^ (-(6 / 5 : ℝ)) = Real.exp (-(6 / 5) * Real.log u) := by
          rw [Real.rpow_def_of_pos hu0]; ring_nf
        rw [e, ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith)
    have := mul_le_mul_of_nonneg_left hm hA
    linarith
  · linarith

/-- The start of (13.17): `J₀(0)/B(0) ≤ 1/64` from `J₀(0)/m₀ ≤ C(1 + log Λ)/Λ⁴`. -/
private theorem hrm_X0 {Bs K u sss J c : ℝ} (hK : 0 < K) (hu : 0 < u) (hBs : 0 < Bs)
    (hsss : 0 ≤ sss) (hc : 0 ≤ c)
    (hφ : ∀ t, min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))) ≤ hiPhi t ∧
      hiPhi t ≤ 2 * min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))))
    (hJ : J / K ≤ c) (hN3 : c ≤ 1 / 64 * (4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(10 * sss)))) :
    J / hiBarrier Bs K u sss 0 ≤ 1 / 64 := by
  have hA : 0 ≤ 4 * K * u ^ (-(7 / 2 : ℝ)) := by positivity
  have hm : Real.exp (-(10 * sss)) ≤
      min (Real.exp (10 * (0 - sss))) (Real.exp (-(3 * (0 - sss) / 5))) := by
    refine le_min (Real.exp_le_exp.2 (by linarith)) (Real.exp_le_exp.2 (by linarith))
  have hB := (hrm_Benv (sss := sss) (Bs := Bs) hK hu hφ 0).1
  set a := 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(10 * sss)) with ha
  have ha0 : 0 < a := by positivity
  have hB0 : K * a ≤ hiBarrier Bs K u sss 0 := by
    have := mul_le_mul_of_nonneg_left hm hA
    rw [ha]
    nlinarith
  have hBpos : 0 < hiBarrier Bs K u sss 0 := lt_of_lt_of_le (by positivity) hB0
  have e : J / hiBarrier Bs K u sss 0 = J / K * (K / hiBarrier Bs K u sss 0) := by
    field_simp
  have hKB : K / hiBarrier Bs K u sss 0 ≤ 1 / a := by
    rw [div_le_div_iff₀ hBpos ha0]
    linarith
  rw [e]
  calc J / K * (K / hiBarrier Bs K u sss 0) ≤ c * (1 / a) :=
        mul_le_mul hJ hKB (by positivity) hc
    _ ≤ 1 / 64 * a * (1 / a) := mul_le_mul_of_nonneg_right hN3 (by positivity)
    _ = 1 / 64 := by field_simp

/-- The barrier divided by `K`: `B/K ≤ B_*/K + 8Λ^{−7/2}min(e^{10(s−s_{**})},
e^{−3(s−s_{**})/5})`. -/
private theorem hrm_Bf {Bs K u sss : ℝ} (hK : 0 < K) (hu : 0 < u)
    (hφ : ∀ t, min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))) ≤ hiPhi t ∧
      hiPhi t ≤ 2 * min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5)))) (s : ℝ) :
    hiBarrier Bs K u sss s / K ≤ Bs / K + 8 * u ^ (-(7 / 2 : ℝ)) *
      min (Real.exp (10 * (s - sss))) (Real.exp (-(3 / 5 * (s - sss)))) := by
  have h := (hrm_Benv (sss := sss) (Bs := Bs) hK hu hφ s).2
  have e : -(3 * (s - sss) / 5) = -(3 / 5 * (s - sss)) := by ring
  rw [e] at h
  rw [div_le_iff₀ hK]
  calc _ ≤ _ := h
    _ = _ := by field_simp

/-- The barrier against (13.4) [cl:envelope] up to `s₁ = 3 log Y`: `B/2K`, the bound on `b`
through (13.9) [cl:basic], and `B/2K ≤ C_eY^{−5.3}` near `s₁`. -/
private theorem hrm_eps {Bs u 𝔪 Y sss Cb : ℝ} (h𝔪 : 0 < 𝔪) (hu1 : 1 ≤ u) (hY1 : 1 ≤ Y)
    (hYu : Y ≤ u) (hBs : 0 < Bs) (hsss : 0 ≤ sss) (hCb : 0 ≤ Cb)
    (hφ : ∀ t, min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))) ≤ hiPhi t ∧
      hiPhi t ≤ 2 * min (Real.exp (10 * t)) (Real.exp (-(3 * t / 5))))
    (h1 : Bs * u ^ 6 ≤ 𝔪) (h2 : 4 * Real.exp (3 * sss / 5) * u ^ (-(3 / 10 : ℝ)) ≤ 1)
    (h3 : 4 * Cb ^ 2 * Bs * u ^ 7 ≤ 𝔪)
    (h4 : 32 * Cb ^ 2 * Real.exp (3 * sss / 5) * u ^ (-(1 / 2 : ℝ)) ≤ 1)
    (h5 : Bs * u ^ 7 ≤ 𝔪) :
    ∀ s, 0 ≤ s → s ≤ 3 * Real.log Y →
      hiBarrier Bs (𝔪 / Y) u sss s / (𝔪 / Y) / 2 ≤ 2 * Real.exp (-s) / Y ^ 2 ∧
      Cb * (1 + u) * (hiBarrier Bs (𝔪 / Y) u sss s / (𝔪 / Y) / 2) ^ (1 / 2 : ℝ) ≤
        Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 : ℝ) * s) ∧
      (3 * Real.log Y - 1 ≤ s → hiBarrier Bs (𝔪 / Y) u sss s / (𝔪 / Y) / 2 ≤
        15 * Real.exp (3 * sss / 5) * Y ^ (-(5.3 : ℝ))) := by
  intro s hs0 hs
  have hu0 : 0 < u := by linarith
  have hY0 : 0 < Y := by linarith
  have hK : 0 < 𝔪 / Y := by positivity
  have hG : hiBarrier Bs (𝔪 / Y) u sss s / (𝔪 / Y) / 2 ≤
      Bs / (𝔪 / Y) / 2 + 4 * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)) := by
    have h := (hrm_Benv (sss := sss) (Bs := Bs) hK hu0 hφ s).2
    have hm := min_le_right (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5)))
    have hA : 0 ≤ 8 * (𝔪 / Y) * u ^ (-(7 / 2 : ℝ)) := by positivity
    have h' := h.trans (by linarith [mul_le_mul_of_nonneg_left hm hA] :
      Bs + 8 * (𝔪 / Y) * u ^ (-(7 / 2 : ℝ)) *
        min (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5))) ≤
      Bs + 8 * (𝔪 / Y) * u ^ (-(7 / 2 : ℝ)) * Real.exp (-(3 * (s - sss) / 5)))
    rw [div_div, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h'
      _ = _ := by field_simp; ring
  have hB0 : 0 ≤ hiBarrier Bs (𝔪 / Y) u sss s / (𝔪 / Y) / 2 := by
    have h := (hrm_Benv (sss := sss) (Bs := Bs) hK hu0 hφ s).1
    have : 0 ≤ 4 * (𝔪 / Y) * u ^ (-(7 / 2 : ℝ)) *
        min (Real.exp (10 * (s - sss))) (Real.exp (-(3 * (s - sss) / 5))) := by positivity
    have : 0 ≤ hiBarrier Bs (𝔪 / Y) u sss s := by linarith
    positivity
  refine ⟨hG.trans (hrm_N5a h𝔪 hu1 hY1 hYu hBs.le h1 h2 hs), ?_,
    fun h => hG.trans (hrm_N5c h𝔪 hY1 hYu hBs.le hsss h5 h)⟩
  refine le_trans ?_ (hrm_N5b h𝔪 hu1 hY1 hYu hBs.le h3 h4 hs0 hs)
  have hC : 0 ≤ Cb * (1 + u) := by positivity
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hB0 hG (by norm_num)) hC

/-- A set with a bound on its measure, named. -/
private theorem hrm_ex {α : Type*} [MeasurableSpace α] {μ : Measure α} {S : Set α} {b : ℝ}
    (h : μ.real S ≤ b) : ∃ S' : Set α, μ.real S' ≤ b ∧ S' = S := ⟨S, h, rfl⟩

/-- A family of sets with a bound on their measures, named. -/
private theorem hrm_exf {α β : Type*} [MeasurableSpace α] {μ : Measure α} {T : β → Set α}
    {b : ℝ} (h : ∀ x, μ.real (T x) ≤ b) :
    ∃ S : β → Set α, (∀ x, μ.real (S x) ≤ b) ∧ S = T := ⟨T, h, rfl⟩

section Good

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*} [∀ k, MeasurableSpace (Ωs k)]

/-- The successful history of §13.3 up to `s₁ = 3 log Y`: at every node with `s_k ≤ s₁` the
positive solution continues, (13.3) holds with error `C_*Δ` and
`‖(I − Q)⁻¹‖ ≤ C_a`, `J₀ ≤ B/2`, (13.4) holds in the form
`ε ≤ 2e^{−s}/Y²`, `b ≤ Y^{−1/2}(1 + log Y)⁶e^{−.02s}`, both sums of (13.7) stay
within `d_M`, `b_M`, and `ε ≤ C_eY^{−5.3}` once `s_k ≥ s₁ − 1`. -/
def HiGood (E 𝔪 ρ Ca Cs Δ dM bM Ce : ℝ) (m : ℂ) (g : GridNodes n) (B : ℝ → ℝ) :
    Set (GridSpace (Site l) n Ωs) :=
  {ω | ∀ k ≤ n, gridTime g k ≤ 3 * Real.log m.im →
    let d := clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) k ω, gridTime g k)
      ((rootPath E (1 / 𝔪) ρ m g ω k).getD 0)
    let d0 := clData E (1 / 𝔪) m.im (0, 0) (fun _ => m)
    let c₀ := d0.β / d0.m
    let s := gridTime g k
    let Q := analyticQ d.G d.β
    let Y := m.im
    let ε := d.J 0 / d.m
    (rootPath E (1 / 𝔪) ρ m g ω k).isSome ∧
      supNorm (fun x => d.ν x - m / (m.im : ℂ)) +
        opNorm (Q - refQ (analyticQ d0.G d0.β) s) ≤ Cs * Δ ∧
      IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ Ca ∧
      LoewnerLe ((1 - Cs * Δ) • refL d0.Lap c₀ s) d.Lap ∧
      LoewnerLe d.Lap ((1 + Cs * Δ) • refL d0.Lap c₀ s) ∧
      d.J 0 ≤ B s / 2 ∧ ε ≤ 2 * Real.exp (-s) / Y ^ 2 ∧
      bQty d ≤ Y ^ (-(1 / 2 : ℝ)) * (1 + Real.log Y) ^ 6 * Real.exp (-(0.02 : ℝ) * s) ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω k).1 ≤ dM ∧
      (comparisonInts E (1 / 𝔪) ρ m g ω k).2 ≤ bM ∧
      (3 * Real.log Y - 1 ≤ s → ε ≤ Ce * Y ^ (-(5.3 : ℝ)))}

end Good

/-! ### The successful history off the failure events -/

section Core

variable {n : ℕ} {Ωs : Fin (n + 1) → Type*}
variable {cg Cg CL CT aρ 𝔪 E K Bs sss sθ Cθ δθ Ca Cs Δ dM bM Ce C₄ δ₄ Cb Kx r₁ tc : ℝ}
  {m : ℂ} {g : GridNodes n} {B : ℝ → ℝ} {ω : GridSpace (Site l) n Ωs}

set_option hygiene false
local notation "§ρ" => (((l : ℝ) ^ 2) ^ (-aρ))
local notation "§ν[" k "]" => (rootPath E (1 / 𝔪) §ρ m g ω k).getD 0
local notation "§p[" k "]" => ((gridX g (1 / 𝔪) k ω, gridTime g k) : (Site l → ℝ) × ℝ)
local notation "§D[" k "]" => clData E (1 / 𝔪) m.im §p[k] §ν[k]
local notation "§D0" => clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)
local notation "§τ" => hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) §ρ m g B dM bM ω
local notation "§br[" k "]" => fun q => (contStep E (1 / 𝔪) §ρ q §ν[k]).getD 0

variable (h𝔪1 : 1 ≤ 𝔪) (hY : 0 < m.im) (hcg : 0 < cg) (hm : FreeRoot l E (1 / 𝔪) m)
  (hgap : FreeGapHyp l 𝔪 E m cg Cg) (hl4 : 𝔪 ^ 4 ≤ (l : ℝ))
  (hT : g.time (Fin.last n) ≤ CT * Real.log 𝔪)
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
  (hbranch : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 → p.2 ≤ CT * Real.log 𝔪 →
    comparisonNode_margin E 𝔪 cg m p ν₀ → ∃ U : Set ((Site l → ℝ) × ℝ),
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪
        (fun q => (contStep E (1 / 𝔪) §ρ q ν₀).getD 0) U p ∧
      (contStep E (1 / 𝔪) §ρ p ν₀).getD 0 = ν₀)
  (hfour : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
    (p : (Site l → ℝ) × ℝ) (x : Site l),
    BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
    (branchCl E (1 / 𝔪) m.im ν p).J 0 ≤ B p.2 →
    (gen (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν B x p' : ℂ)) p).re ≤
        -(1 + deriv B p.2 / B p.2) * fourthX E (1 / 𝔪) m.im ν B x p +
          6 * (∑ i, (branchCl E (1 / 𝔪) m.im ν p).mass i * (branchCl E (1 / 𝔪) m.im ν p).D i x *
            ∑ k, (branchCl E (1 / 𝔪) m.im ν p).P i k * (branchCl E (1 / 𝔪) m.im ν p).D k x) /
              B p.2 + 1 / 64 ∧
      ∑ j, ‖noiseCoef (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν B x p' : ℂ)) p j‖ ^ 2 ≤
        C₄ * (B p.2 / K) ^ (1 / 3 : ℝ))
  (hbq : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
    (p : (Site l → ℝ) × ℝ),
    BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
    bQty (branchCl E (1 / 𝔪) m.im ν p) ≤ Cb * (1 + Real.log 𝔪) *
      Real.sqrt ((branchCl E (1 / 𝔪) m.im ν p).J 0 / K))
  (hBpos : ∀ s, 0 < B s) (hB25 : ∀ s, 2 / 5 ≤ 1 + deriv B s / B s)
  (hph1 : ∀ s, 0 ≤ s → s ≤ sss - 1 → 9 ≤ deriv B s / B s)
  (hph2 : ∀ s, sss - 1 < s → 6 * (if s ≤ 2 * Real.log (Real.log 𝔪) then 𝔪 ^ (0.6 : ℝ)
    else Cθ) / B s ≤ 3 / 64)
  (hsθ : sθ ≤ sss - 1)
  (hK : 1 / (1 / 𝔪 * m.im) = K) (hK0 : 0 < K) (hmesh1 : g.mesh ≤ 1) (hBs0 : 0 ≤ Bs)
  (hCb : 0 < Cb)
  (hBf : ∀ s, B s / K ≤ Bs / K + 8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) *
    min (Real.exp (10 * (s - sss))) (Real.exp (-(3 / 5 * (s - sss)))))
  (hdMf : Cb * (1 + Real.log 𝔪) * (3 * Real.log m.im * (Bs / K / 2) ^ (1 / 2 : ℝ) +
    (8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) / 2) ^ (1 / 2 : ℝ) *
      (Real.exp (1 / 2 * (3 / 5)) * (1 / (1 / 2 * 10) + 1 / (1 / 2 * (3 / 5))))) ≤ dM)
  (hbMf : 3 * Real.log m.im * (Bs / K / 2) ^ (2 / 3 : ℝ) +
    (8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) / 2) ^ (2 / 3 : ℝ) *
      (Real.exp (2 / 3 * (3 / 5)) * (1 / (2 / 3 * 10) + 1 / (2 / 3 * (3 / 5)))) +
    (3 * Real.log m.im * (Bs / K / 2) ^ (1 : ℝ) +
      (8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) / 2) ^ (1 : ℝ) *
        (Real.exp (1 * (3 / 5)) * (1 / (1 * 10) + 1 / (1 * (3 / 5))))) ≤ bM)
  (hexp : ∀ (x : Site l) (k : ℕ), comparisonStep_good E 𝔪 cg §ρ m g ω k →
    (∀ a b, |hiStep_quadProc E 𝔪 cg §ρ m g B x k ω a b| ≤ Kx) ∧
    (k < n → ‖gridX g (1 / 𝔪) (k + 1) ω - gridX g (1 / 𝔪) k ω‖ +
        (gridTime g (k + 1) - gridTime g k) < r₁ →
      rootPath E (1 / 𝔪) §ρ m g ω (k + 1) = some ((contStep E (1 / 𝔪) §ρ
        (gridX g (1 / 𝔪) (k + 1) ω, gridTime g (k + 1)) §ν[k]).getD 0) ∧
      |fourthX E (1 / 𝔪) m.im (fun _ => §ν[k + 1]) B x §p[k + 1] -
          fourthX E (1 / 𝔪) m.im (fun _ => §ν[k]) B x §p[k] -
          (gridTime g (k + 1) - gridTime g k) * (gen (1 / 𝔪) (fun q =>
            (fourthX E (1 / 𝔪) m.im (fun q' => (contStep E (1 / 𝔪) §ρ q' §ν[k]).getD 0) B x q :
              ℂ)) §p[k]).re -
          (∑ y, (gridX g (1 / 𝔪) (k + 1) ω - gridX g (1 / 𝔪) k ω) y *
            hiStep_linProc E 𝔪 cg §ρ m g B x k ω y) -
          g.stepVarN (1 / 𝔪) k / 2 * (drawAt ω k ⬝ᵥ (hiStep_quadProc E 𝔪 cg §ρ m g B x k ω *ᵥ
            drawAt ω k) - (hiStep_quadProc E 𝔪 cg §ρ m g B x k ω).trace)| ≤
        Kx * (‖gridX g (1 / 𝔪) (k + 1) ω - gridX g (1 / 𝔪) k ω‖ ^ 3 +
          (gridTime g (k + 1) - gridTime g k) ^ (3 / 2 : ℝ))))
  (hmax : ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
    Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if j < min §τ n then
      hiStep_linProc E 𝔪 cg §ρ m g B x j ω else 0) y * drawAt ω j y < 1 / 16)
  (hmax' : ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
    Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if j < min §τ n then
      -hiStep_linProc E 𝔪 cg §ρ m g B x j ω else 0) y * drawAt ω j y < 1 / 16)
  (hch : ∀ (x : Site l), ∀ i ≤ n, |∑ j ∈ Finset.range i, g.stepVarN (1 / 𝔪) j *
    (drawAt ω j ⬝ᵥ ((if j < min §τ n then hiStep_quadProc E 𝔪 cg §ρ m g B x j ω else 0) *ᵥ
      drawAt ω j) - Matrix.trace (if j < min §τ n then hiStep_quadProc E 𝔪 cg §ρ m g B x j ω
        else 0))| < 1 / 32)
  (hball : ∀ j < n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ +
    (gridTime g (j + 1) - gridTime g j) < r₁)
  (hcube : ∑ j ∈ Finset.range n, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 < tc)
  (hKx : 0 ≤ Kx) (hrem : Kx * tc + Kx * (Real.sqrt g.mesh * (CT * Real.log 𝔪)) ≤ 1 / 64)
  (hX0f : (§D0).J 0 / B 0 ≤ 1 / 64)
  (hεc : ∀ s, 0 ≤ s → s ≤ 3 * Real.log m.im →
    B s / K / 2 ≤ 2 * Real.exp (-s) / m.im ^ 2 ∧
    Cb * (1 + Real.log 𝔪) * (B s / K / 2) ^ (1 / 2 : ℝ) ≤
      m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 * Real.exp (-(0.02 : ℝ) * s) ∧
    (3 * Real.log m.im - 1 ≤ s → B s / K / 2 ≤ Ce * m.im ^ (-(5.3 : ℝ))))

include h𝔪1 hcg hm hgap hη hcmp in
/-- Up to the stop of §13.3 the continued solution is a positive root at the node, the margin
holds and the node is good. -/
private theorem hrm_at {k : ℕ} (hk : k ≤ min §τ n) :
    rootPath E (1 / 𝔪) §ρ m g ω k = some §ν[k] ∧
      IsPositiveRoot (respHam (gridX g (1 / 𝔪) k ω)) E (remVar (1 / 𝔪) (gridTime g k))
        §ν[k] ∧
      comparisonNode_margin E 𝔪 cg m §p[k] §ν[k] ∧
      comparisonStep_good E 𝔪 cg §ρ m g ω k := by
  obtain ⟨hs, h1, -, h2, h3⟩ := hcmp k hk
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hs
  have hνe : (rootPath E (1 / 𝔪) §ρ m g ω k).getD 0 = ν := by rw [hν, Option.getD_some]
  have hroot := hrm_pathRoot E (1 / 𝔪) §ρ m g ω k hν
  rw [← hνe] at hroot
  have hmarg : comparisonNode_margin E 𝔪 cg m §p[k] §ν[k] :=
    hrm_margin (by linarith) hcg hm hgap ((highRatioSteps_time g).1 k).1 hroot hη h1 h2 h3
  exact ⟨by rw [hνe]; exact hν, hroot, hmarg, hs, hmarg⟩

include h𝔪1 hY hcg hm hgap hl4 hη0 hη hηθ hcmp hinj in
/-- (13.15) [cl:inj] at `θ = 1/150` at a node up to the stop with `s ≤ s₁`. -/
private theorem hrm_injAt {k : ℕ} (hk : k ≤ min §τ n) (hs : gridTime g k ≤ 3 * Real.log m.im)
    (hsθ' : sθ ≤ gridTime g k) (f : Site l → ℝ) :
    ∑ x, (§D[k]).mass x * f x * ∑ b, (§D[k]).P x b * f b ≤
      1 / 150 * (∑ x, (§D[k]).mass x * f x ^ 2) +
        (if gridTime g k ≤ 2 * Real.log (Real.log 𝔪) then 𝔪 ^ (0.6 : ℝ) else Cθ) *
          (∑ x, (§D[k]).mass x * |f x|) ^ 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, hroot, -, -⟩ := hrm_at h𝔪1 hcg hm hgap hη hcmp hk
  obtain ⟨-, h1, -, h2, h3⟩ := hcmp k hk
  obtain ⟨-, hmass, -, -, hP0, hrev, hrow, -⟩ := highRatioSteps_node (q := §p[k]) hγ hY hroot
  have hs0 := ((highRatioSteps_time g).1 k).1
  have hR := hrm_refL_nonneg h𝔪0 hcg hm hgap hs0
  have hsup : 0 ≤ opNorm (analyticQ (§D[k]).G (§D[k]).β -
      refQ (analyticQ (§D0).G (§D0).β) (gridTime g k)) := Real.sInf_nonneg fun t ht => ht.1
  have hν : supNorm (fun x => (§D[k]).ν x - m / (m.im : ℂ)) ≤ Cs * Δ :=
    (le_add_of_nonneg_right hsup).trans h1
  have hc1 : min 1 cg ≤ 1 := min_le_left _ _
  have hη1 : Cs * Δ ≤ 1 := by linarith only [hη, hc1]
  have hηδ : Cs * Δ ≤ δθ := by linarith only [hηθ, hη0]
  refine hinj (gridTime g k) (§D[k]) hmass hrev hP0 hrow
    (hrm_mass hγ rfl hY hη0 hη1 hηθ hν) (fun f => ?_) (fun f => ?_) hsθ' ?_ f
  · exact (hrm_smul_mono hR (by linarith only [hηδ] : 1 - δθ ≤ 1 - Cs * Δ) f).trans (h2 f)
  · exact (h3 f).trans (hrm_smul_mono hR (by linarith only [hηδ] : 1 + Cs * Δ ≤ 1 + δθ) f)
  · have hY32 : 0 < m.im ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hY _
    have he : Real.exp (gridTime g k / 2) ≤ m.im ^ (3 / 2 : ℝ) := by
      rw [Real.rpow_def_of_pos hY]
      exact Real.exp_le_exp.2 (by linarith only [hs])
    rw [div_le_iff₀ hY32]
    have h1' : 𝔪 ≤ 𝔪 ^ 4 := le_self_pow₀ h𝔪1 (by norm_num)
    have h2' : 1 ≤ m.im ^ (3 / 2 : ℝ) := by
      refine le_trans ?_ he
      exact Real.one_le_exp (by linarith only [hs0])
    calc 𝔪 * Real.exp (gridTime g k / 2) ≤ 𝔪 * m.im ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_left he h𝔪0.le
      _ ≤ (l : ℝ) * m.im ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (h1'.trans hl4) hY32.le

include h𝔪1 hY hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBpos hB25 hph1 hph2 hsθ in
/-- The drift of `X_x` of §13.3 at a node up to the stop with `s ≤ s₁` and `J₀ ≤ B`:
`𝓛X_x ≤ −(7/20)X_x + 1/16` along the continuation step. -/
private theorem hrm_driftAt {k : ℕ} (hk : k ≤ min §τ n) (hs : gridTime g k ≤ 3 * Real.log m.im)
    (hJ : (§D[k]).J 0 ≤ B (gridTime g k)) (x : Site l) :
    (gen (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im §br[k] B x p' : ℂ)) §p[k]).re ≤
      -(7 / 20) * fourthX E (1 / 𝔪) m.im (fun _ => §ν[k]) B x §p[k] + 1 / 16 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, hroot, hmarg, -⟩ := hrm_at h𝔪1 hcg hm hgap hη hcmp hk
  have hs0 := ((highRatioSteps_time g).1 k).1
  have hsT : gridTime g k ≤ CT * Real.log 𝔪 := ((highRatioSteps_time g).1 k).2.trans hT
  obtain ⟨U, hBS, hνp⟩ := hbranch §p[k] §ν[k] hs0 hsT hmarg
  have hJ' : (branchCl E (1 / 𝔪) m.im §br[k] §p[k]).J 0 ≤ B (§p[k]).2 := by
    simp only [branchCl, hνp]
    exact hJ
  refine hrm_nodeDrift (sss := sss) (sθ := sθ) (p := §p[k]) (ν₀ := §ν[k]) (ν := §br[k]) hγ hY
    hνp hroot B (hBpos _) (hB25 _) (fun h => hph1 _ hs0 h) hsθ (fun h => hph2 _ h)
    (fun h f => ?_) x (hfour _ U _ x hBS hJ').1
  exact hrm_injAt h𝔪1 hY hcg hm hgap hl4 hη0 hη hηθ hcmp hinj hk hs h f

omit [NeZero l] in
/-- A left Riemann sum of `(B/2K)^p` along the grid (`0 < p ≤ 1`) through
`φ ≤ 2min(e^{10t}, e^{−3t/5})`. -/
private theorem hrm_rsB (hmesh1 : g.mesh ≤ 1) (hK0 : 0 < K) (hBs0 : 0 ≤ Bs)
    (hΛ0 : 0 ≤ Real.log 𝔪) (hBpos : ∀ s, 0 < B s)
    (hBf : ∀ s, B s / K ≤ Bs / K + 8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) *
      min (Real.exp (10 * (s - sss))) (Real.exp (-(3 / 5 * (s - sss)))))
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (i : ℕ) :
    ∑ j ∈ Finset.range i, (gridTime g (j + 1) - gridTime g j) * (B (gridTime g j) / K / 2) ^ p ≤
      gridTime g i * (Bs / K / 2) ^ p + (8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) / 2) ^ p *
        (Real.exp (p * (3 / 5)) * (1 / (p * 10) + 1 / (p * (3 / 5)))) := by
  obtain ⟨hs0', -, -, hΔm, -, hmono, -⟩ := hrm_grid g
  have h := highRatioSteps_rsPow (s := gridTime g) (c := sss) hmono
    (fun j => (hΔm j).trans hmesh1) (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 3 / 5)
    (by positivity : 0 ≤ Bs / K / 2)
    (by have := Real.rpow_nonneg hΛ0 (-(7 / 2 : ℝ)); positivity :
      0 ≤ 8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ)) / 2) hp hp1
    (fun j => B (gridTime g j) / K / 2) (fun j => by have := hBpos (gridTime g j); positivity)
    (fun j => by have := hBf (gridTime g j); linarith) i
  rw [hs0', sub_zero] at h
  exact h

omit [NeZero l] in
/-- `v(N/r) ≤ Δc` from `v ≤ rΔ` and `N ≤ c`. -/
private theorem hrm_capArith {v r N Δ c : ℝ} (hr : 0 < r) (hN0 : 0 ≤ N)
    (hΔ : 0 ≤ Δ) (hv : v ≤ r * Δ) (hN : N ≤ c) : v * (N / r) ≤ Δ * c := by
  calc v * (N / r) ≤ r * Δ * (N / r) := mul_le_mul_of_nonneg_right hv (div_nonneg hN0 hr.le)
    _ = Δ * N := by field_simp
    _ ≤ Δ * c := mul_le_mul_of_nonneg_left hN hΔ

include h𝔪1 hT hbranch hfour hBpos hK0 hmesh1 hBs0 hBf in
/-- The quadratic variation of the stopped first-order coefficient of `X_x` of §13.3 along the
grid, through the noise bound of (13.17) [cl:fourth] and the Riemann sum of `(B/K)^{1/3}`. -/
private theorem hrm_cap (hC₄ : 0 ≤ C₄) (hdM0 : 0 ≤ dM) (hbM0 : 0 ≤ bM) (x : Site l) :
    ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, (if j < min §τ n then
      hiStep_linProc E 𝔪 cg §ρ m g B x j ω else 0) y ^ 2 ≤
    C₄ * (CT * Real.log 𝔪 * (Bs / K) ^ (1 / 3 : ℝ) +
      (8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ))) ^ (1 / 3 : ℝ) *
        (Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5))))) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  obtain ⟨hs0', -, hΔ0, hΔm, -, hmono, hsb⟩ := hrm_grid g
  have hterm : ∀ j, g.stepVarN (1 / 𝔪) j * ∑ y, (if j < min §τ n then
      hiStep_linProc E 𝔪 cg §ρ m g B x j ω else 0) y ^ 2 ≤
      (gridTime g (j + 1) - gridTime g j) * (C₄ * (B (gridTime g j) / K) ^ (1 / 3 : ℝ)) := by
    intro j
    obtain ⟨-, hv, -⟩ := highRatioSteps_stepVar g hγ.le j
    have hR0 : 0 ≤ (gridTime g (j + 1) - gridTime g j) *
        (C₄ * (B (gridTime g j) / K) ^ (1 / 3 : ℝ)) := by
      have := hΔ0 j
      have := hBpos (gridTime g j)
      positivity
    by_cases hj : j < min §τ n
    · simp only [hj, ↓reduceIte]
      by_cases hgood : comparisonStep_good E 𝔪 cg §ρ m g ω j
      · have hlin : ∀ y, hiStep_linProc E 𝔪 cg §ρ m g B x j ω y =
            fderiv ℝ (fun Z => fourthX E (1 / 𝔪) m.im §br[j] B x (Z, (§p[j]).2)) (§p[j]).1
              (Pi.single y 1) := fun y => by
          simp only [hiStep_linProc, hgood, ↓reduceIte]
        simp only [hlin]
        have hrem : 0 < remVar (1 / 𝔪) (§p[j]).2 := by unfold remVar; positivity
        rw [hrm_lin_sq (1 / 𝔪) (fourthX E (1 / 𝔪) m.im §br[j] B x) §p[j] hrem]
        have hs0 := ((highRatioSteps_time g).1 j).1
        have hsT : gridTime g j ≤ CT * Real.log 𝔪 := ((highRatioSteps_time g).1 j).2.trans hT
        obtain ⟨U, hBS, hνp⟩ := hbranch §p[j] §ν[j] hs0 hsT hgood.2
        have hJ : (branchCl E (1 / 𝔪) m.im §br[j] §p[j]).J 0 ≤ B (§p[j]).2 := by
          simp only [branchCl, hνp]
          exact (hiStop_prefix E (1 / 𝔪) §ρ m g B hdM0 hbM0 ω).2 j
            (lt_of_lt_of_le hj (min_le_left _ _))
        have hN := (hfour _ U _ x hBS hJ).2
        exact hrm_capArith hrem (Finset.sum_nonneg fun _ _ => by positivity) (hΔ0 j) hv hN
      · simp only [hiStep_linProc, hgood, ↓reduceIte, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
        exact hR0
    · simp only [hj, ↓reduceIte, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Finset.sum_const_zero, mul_zero]
      exact hR0
  have hR := highRatioSteps_rsPow (s := gridTime g) (c := sss) hmono
    (fun j => (hΔm j).trans hmesh1) (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 3 / 5)
    (by positivity : 0 ≤ Bs / K)
    (by have := Real.rpow_nonneg hΛ0 (-(7 / 2 : ℝ)); positivity :
      0 ≤ 8 * Real.log 𝔪 ^ (-(7 / 2 : ℝ))) (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num)
    (fun j => B (gridTime g j) / K) (fun j => by have := hBpos (gridTime g j); positivity)
    (fun j => hBf (gridTime g j)) n
  rw [hs0', sub_zero] at hR
  have hsn : gridTime g n * (Bs / K) ^ (1 / 3 : ℝ) ≤ CT * Real.log 𝔪 * (Bs / K) ^ (1 / 3 : ℝ) :=
    mul_le_mul_of_nonneg_right ((hsb n).2.trans hT) (by positivity)
  calc _ ≤ ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) *
        (C₄ * (B (gridTime g j) / K) ^ (1 / 3 : ℝ)) := Finset.sum_le_sum fun j _ => hterm j
    _ = C₄ * ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) *
        (B (gridTime g j) / K) ^ (1 / 3 : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hC₄

include h𝔪1 hY hcg hm hgap hT hη hcmp hbranch hbq hK hK0 hmesh1 hBf hBpos hBs0 hCb hdMf hbMf in
/-- Both sums of (13.7) [cl:integrals] at node `i` from `J₀ ≤ B/2` at the earlier nodes
up to the stop, through (13.9) [cl:basic]. -/
private theorem hrm_ints {i : ℕ}
    (hi : ∀ j < i, j ≤ min §τ n ∧ (§D[j]).J 0 ≤ B (gridTime g j) / 2)
    (hs : gridTime g i ≤ 3 * Real.log m.im) :
    (comparisonInts E (1 / 𝔪) §ρ m g ω i).1 ≤ dM ∧
      (comparisonInts E (1 / 𝔪) §ρ m g ω i).2 ≤ bM := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  obtain ⟨-, -, hΔ0, -, -, -, -⟩ := hrm_grid g
  have hΛ0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hm' : ∀ j, (§D[j]).m = K := fun j => hK
  have hε : ∀ j < i, (§D[j]).J 0 / (§D[j]).m ≤ B (gridTime g j) / K / 2 := fun j hj => by
    rw [hm', div_right_comm]
    exact div_le_div_of_nonneg_right (hi j hj).2 hK0.le
  have hε0 : ∀ j, 0 ≤ (§D[j]).J 0 / (§D[j]).m := fun j => by
    rw [hm']
    exact div_nonneg (hrm_J_nonneg hγ hY _ _) hK0.le
  have hC0 : 0 ≤ Cb * (1 + Real.log 𝔪) := by positivity
  have hterm1 : ∀ j < i, (gridTime g (j + 1) - gridTime g j) *
      (Real.sqrt ((§D[j]).J 0 / (§D[j]).m) + supNorm (§D[j]).v) ≤
        Cb * (1 + Real.log 𝔪) * ((gridTime g (j + 1) - gridTime g j) *
          (B (gridTime g j) / K / 2) ^ (1 / 2 : ℝ)) := by
    intro j hj
    obtain ⟨hjτ, -⟩ := hi j hj
    obtain ⟨-, -, hmarg, -⟩ := hrm_at h𝔪1 hcg hm hgap hη hcmp hjτ
    have hs0 := ((highRatioSteps_time g).1 j).1
    have hsT : gridTime g j ≤ CT * Real.log 𝔪 := ((highRatioSteps_time g).1 j).2.trans hT
    obtain ⟨U, hBS, hνp⟩ := hbranch §p[j] §ν[j] hs0 hsT hmarg
    have hb := hbq _ U _ hBS
    simp only [branchCl, hνp] at hb
    have hop : 0 ≤ opNorm (§D[j]).Vc := Real.sInf_nonneg fun t ht => ht.1
    have hsq : Real.sqrt ((§D[j]).J 0 / K) ≤ (B (gridTime g j) / K / 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (hm' j ▸ hε j hj)
    have h2 := mul_le_mul_of_nonneg_left hsq hC0
    unfold bQty at hb
    rw [hm'] at hb ⊢
    have h3 : Real.sqrt ((§D[j]).J 0 / K) + supNorm (§D[j]).v ≤
        Cb * (1 + Real.log 𝔪) * (B (gridTime g j) / K / 2) ^ (1 / 2 : ℝ) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (hΔ0 j)
    linarith
  have hterm2 : ∀ j < i, (gridTime g (j + 1) - gridTime g j) *
      (((§D[j]).J 0 / (§D[j]).m) ^ (2 / 3 : ℝ) + (§D[j]).J 0 / (§D[j]).m) ≤
        (gridTime g (j + 1) - gridTime g j) * (B (gridTime g j) / K / 2) ^ (2 / 3 : ℝ) +
          (gridTime g (j + 1) - gridTime g j) * (B (gridTime g j) / K / 2) ^ (1 : ℝ) := by
    intro j hj
    have h1 := Real.rpow_le_rpow (hε0 j) (hε j hj) (by norm_num : (0 : ℝ) ≤ 2 / 3)
    have h2 := hε j hj
    rw [Real.rpow_one]
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) (hΔ0 j)
  have hR := fun (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) =>
    hrm_rsB (g := g) (sss := sss) hmesh1 hK0 hBs0 hΛ0 hBpos hBf hp hp1 i
  have hc1 : ∀ p : ℝ, 0 ≤ (Bs / K / 2) ^ p := fun p => by positivity
  have hY3 : ∀ p : ℝ, gridTime g i * (Bs / K / 2) ^ p ≤
      3 * Real.log m.im * (Bs / K / 2) ^ p := fun p => mul_le_mul_of_nonneg_right hs (hc1 p)
  constructor
  · simp only [comparisonInts]
    calc _ ≤ ∑ j ∈ Finset.range i, Cb * (1 + Real.log 𝔪) * ((gridTime g (j + 1) -
          gridTime g j) * (B (gridTime g j) / K / 2) ^ (1 / 2 : ℝ)) :=
          Finset.sum_le_sum fun j hj => hterm1 j (Finset.mem_range.1 hj)
      _ = Cb * (1 + Real.log 𝔪) * ∑ j ∈ Finset.range i, (gridTime g (j + 1) -
          gridTime g j) * (B (gridTime g j) / K / 2) ^ (1 / 2 : ℝ) := by rw [Finset.mul_sum]
      _ ≤ dM := by
          refine le_trans (mul_le_mul_of_nonneg_left (hR (1 / 2) (by norm_num) (by norm_num))
            hC0) (le_trans (mul_le_mul_of_nonneg_left ?_ hC0) hdMf)
          have := hY3 (1 / 2)
          linarith
  · simp only [comparisonInts]
    calc _ ≤ ∑ j ∈ Finset.range i, ((gridTime g (j + 1) - gridTime g j) *
          (B (gridTime g j) / K / 2) ^ (2 / 3 : ℝ) + (gridTime g (j + 1) - gridTime g j) *
            (B (gridTime g j) / K / 2) ^ (1 : ℝ)) :=
          Finset.sum_le_sum fun j hj => hterm2 j (Finset.mem_range.1 hj)
      _ ≤ bM := by
          rw [Finset.sum_add_distrib]
          have h1 := hR (2 / 3) (by norm_num) (by norm_num)
          have h2 := hR 1 (by norm_num) le_rfl
          have h3 := hY3 (2 / 3)
          have h4 := hY3 1
          linarith

include h𝔪1 hY hcg hm hgap hT hη hcmp hbranch hbq hK hK0 hmesh1 hBf hBpos hBs0 hCb hdMf hbMf in
/-- The stop of §13.3 has not occurred at a node `k` with `s_k ≤ s₁` once `J₀ ≤ B/2` at every
earlier node up to the stop. -/
private theorem hrm_tau {k : ℕ} (hk : k ≤ n)
    (hi : ∀ j < k, j ≤ min §τ n ∧ (§D[j]).J 0 ≤ B (gridTime g j) / 2)
    (hs : gridTime g k ≤ 3 * Real.log m.im) : k ≤ min §τ n := by
  refine le_min ?_ hk
  have hmono := (highRatioSteps_time g).2
  unfold hiStop
  refine Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    fun i hi' => ((hi i hi').2.trans (half_le_self (hBpos _).le)), fun i hi' => ?_⟩)
  exact hrm_ints h𝔪1 hY hcg hm hgap hT hη hcmp hbranch hbq hBpos hK hK0 hmesh1 hBs0 hCb hBf
    hdMf hbMf (fun j hj => hi j (by omega)) ((hmono i k hi').trans hs)

include h𝔪1 hY hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBpos hB25 hph1 hph2 hsθ
  hmesh1 hexp hmax hmax' hch hball hcube hKx hrem hX0f in
/-- The ratio of (13.17) at a node `k` up to the stop with `s_k ≤ s₁`: `X_x ≤ 1/2`, by the
damped recursion of `X_x` along the grid with the drift `−(7/20)X_x + 1/16`, the linear and
quadratic martingales below `1/16` and `1/64`, and the cubic remainders. -/
private theorem hrm_Xk {k : ℕ} (hkτ : k ≤ min §τ n) (hs : gridTime g k ≤ 3 * Real.log m.im)
    (hi : ∀ j < k, (§D[j]).J 0 ≤ B (gridTime g j) / 2) (x : Site l) :
    fourthX E (1 / 𝔪) m.im (fun _ => §ν[k]) B x §p[k] ≤ 1 / 2 := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hkn : k ≤ n := hkτ.trans (min_le_right _ _)
  obtain ⟨hs0', hmesh0, hΔ0, hΔm, hssum, hmono, hsb⟩ := hrm_grid g
  obtain ⟨X, hX⟩ : ∃ X : ℕ → ℝ, X = fun j => fourthX E (1 / 𝔪) m.im (fun _ => §ν[j]) B x §p[j] :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ℕ → ℝ, L = fun j => ∑ i ∈ Finset.range j,
      ∑ y, (gridX g (1 / 𝔪) (i + 1) ω - gridX g (1 / 𝔪) i ω) y *
        hiStep_linProc E 𝔪 cg §ρ m g B x i ω y := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ → ℝ, Q = fun j => ∑ i ∈ Finset.range j,
      g.stepVarN (1 / 𝔪) i / 2 * (drawAt ω i ⬝ᵥ (hiStep_quadProc E 𝔪 cg §ρ m g B x i ω *ᵥ
        drawAt ω i) - (hiStep_quadProc E 𝔪 cg §ρ m g B x i ω).trace) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ, r = fun j => Kx * (‖gridX g (1 / 𝔪) (j + 1) ω -
      gridX g (1 / 𝔪) j ω‖ ^ 3 + (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ)) := ⟨_, rfl⟩
  -- the step inequality
  have hstep : ∀ j < k, X (j + 1) - (1 - 7 / 20 * (gridTime g (j + 1) - gridTime g j)) * X j ≤
      1 / 16 * (gridTime g (j + 1) - gridTime g j) + (L (j + 1) - L j) + (Q (j + 1) - Q j) +
        r j := by
    intro j hj
    have hjτ : j ≤ min §τ n := hj.le.trans hkτ
    have hjn : j < n := lt_of_lt_of_le hj hkn
    obtain ⟨-, -, -, hgood⟩ := hrm_at h𝔪1 hcg hm hgap hη hcmp hjτ
    have hsj : gridTime g j ≤ 3 * Real.log m.im := (hmono hj.le).trans hs
    have hdr := hrm_driftAt h𝔪1 hY hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBpos
      hB25 hph1 hph2 hsθ hjτ hsj ((hi j hj).trans (half_le_self (hBpos _).le)) x
    obtain ⟨-, habs⟩ := (hexp x j hgood).2 hjn (hball j hjn)
    have h1 := (abs_le.1 habs).2
    have h2 := mul_le_mul_of_nonneg_left hdr (hΔ0 j)
    have e : (gridTime g (j + 1) - gridTime g j) *
        (-(7 / 20) * fourthX E (1 / 𝔪) m.im (fun _ => §ν[j]) B x §p[j] + 1 / 16) =
        -(7 / 20) * ((gridTime g (j + 1) - gridTime g j) *
          fourthX E (1 / 𝔪) m.im (fun _ => §ν[j]) B x §p[j]) +
          1 / 16 * (gridTime g (j + 1) - gridTime g j) := by ring
    rw [e] at h2
    simp only [hX, hL, hQ, hr, Finset.sum_range_succ, add_sub_cancel_left]
    linarith
  -- the martingales
  have hLb : ∀ i ≤ k, |L i| ≤ 1 / 16 := by
    intro i hi'
    have hin : i ≤ n := hi'.trans hkn
    have e1 : ∀ (c : ℝ) (F : ℕ → Site l → ℝ), (∀ j < i, F j = c • hiStep_linProc E 𝔪 cg §ρ m g
        B x j ω) → ∑ j ∈ Finset.range i, (1 : ℝ) * Real.sqrt (g.stepVarN (1 / 𝔪) j) *
          ∑ y, (if j < min §τ n then F j else 0) y * drawAt ω j y = c * L i := by
      intro c F hF
      rw [hL, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.1 hj
      have hjτ : j < min §τ n := lt_of_lt_of_le hj' (hi'.trans hkτ)
      simp only [hjτ, ↓reduceIte]
      rw [hF j hj', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Pi.sub_apply, hrm_gridX_succ, Pi.smul_apply, smul_eq_mul]
      ring
    have h1 := hmax x i hin
    have h2 := hmax' x i hin
    rw [e1 1 _ (fun j _ => (one_smul _ _).symm)] at h1
    rw [e1 (-1) _ (fun j _ => by rw [neg_one_smul])] at h2
    rw [abs_le]
    constructor <;> linarith
  have hQb : ∀ i ≤ k, |Q i| ≤ 1 / 64 := by
    intro i hi'
    have hin : i ≤ n := hi'.trans hkn
    have h1 := hch x i hin
    have e1 : ∑ j ∈ Finset.range i, g.stepVarN (1 / 𝔪) j *
        (drawAt ω j ⬝ᵥ ((if j < min §τ n then hiStep_quadProc E 𝔪 cg §ρ m g B x j ω else 0) *ᵥ
          drawAt ω j) - Matrix.trace (if j < min §τ n then hiStep_quadProc E 𝔪 cg §ρ m g B x j ω
            else 0)) = 2 * Q i := by
      rw [hQ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjτ : j < min §τ n := lt_of_lt_of_le (Finset.mem_range.1 hj) (hi'.trans hkτ)
      simp only [hjτ, ↓reduceIte]
      ring
    rw [e1, abs_mul, abs_two] at h1
    linarith
  have hr0 : ∀ j < k, 0 ≤ r j := fun j _ => by
    rw [hr]
    have := hΔ0 j
    positivity
  have hdamp := highRatioSteps_damp (a := 7 / 20) (b := 1 / 16) (cL := 1 / 16) (cQ := 1 / 64)
    (by norm_num) (by norm_num) (Δ := fun j => gridTime g (j + 1) - gridTime g j) hΔ0
    (fun j => by have := (hΔm j).trans hmesh1; have := hΔ0 j; linarith) X L Q r k
    (by rw [hL]; simp) (by rw [hQ]; simp) hLb hQb hr0 hstep
  -- the start
  have hX0 : |X 0| ≤ 1 / 64 := by
    have h0τ : 0 ≤ min §τ n := Nat.zero_le _
    obtain ⟨hs0, -⟩ := hcmp 0 h0τ
    obtain ⟨-, hroot, -, -⟩ := hrm_at h𝔪1 hcg hm hgap hη hcmp h0τ
    obtain ⟨-, hle, hnn⟩ := hrm_JX (q := §p[0]) hγ hY hroot B (hBpos _)
    have hν0 := hrm_path0 E (1 / 𝔪) §ρ hγ (by positivity) m hm g ω hs0
    obtain ⟨hx0, ht0⟩ := hrm_node0 (l := l) g (1 / 𝔪) ω
    have h1 := hle x
    have h2 := hnn x
    rw [hν0, hx0, ht0] at h1 h2
    rw [hX, abs_le]
    simp only [hν0, hx0, ht0]
    constructor <;> linarith
  -- the cubic remainders
  have hrsum : ∑ j ∈ Finset.range k, r j ≤ 1 / 64 := by
    have hc : ∑ j ∈ Finset.range k, ‖gridX g (1 / 𝔪) (j + 1) ω - gridX g (1 / 𝔪) j ω‖ ^ 3 ≤
        tc := by
      refine le_trans ?_ hcube.le
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hkn)
        fun j _ _ => by positivity
    have hd : ∀ j, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
        Real.sqrt g.mesh * (gridTime g (j + 1) - gridTime g j) := fun j => by
      have hΔ := hΔ0 j
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add' hΔ (by norm_num),
        Real.rpow_one, ← Real.sqrt_eq_rpow, mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hΔm j)) hΔ
    have hd' : ∑ j ∈ Finset.range k, (gridTime g (j + 1) - gridTime g j) ^ (3 / 2 : ℝ) ≤
        Real.sqrt g.mesh * (CT * Real.log 𝔪) := by
      refine (Finset.sum_le_sum fun j _ => hd j).trans ?_
      rw [← Finset.mul_sum, hssum]
      exact mul_le_mul_of_nonneg_left ((hsb k).2.trans hT) (Real.sqrt_nonneg _)
    rw [hr, ← Finset.mul_sum, Finset.sum_add_distrib]
    have := mul_le_mul_of_nonneg_left (add_le_add hc hd') hKx
    linarith
  have hfin : X k ≤ 1 / 2 := by
    have := hdamp
    norm_num at this
    linarith
  rw [hX] at hfin
  exact hfin

include h𝔪1 hY hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hbq hBpos hB25 hph1 hph2 hsθ
  hK hK0 hmesh1 hBs0 hCb hBf hdMf hbMf hexp hmax hmax' hch hball hcube hKx hrem hX0f hεc in
/-- Off the failure events of §13.3 the history is successful up to `s₁ = 3 log Y`. -/
private theorem hrm_core :
    ω ∈ HiGood (l := l) (Ωs := Ωs) E 𝔪 §ρ Ca Cs Δ dM bM Ce m g B := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hmono := (highRatioSteps_time g).2
  have hind : ∀ k, k ≤ n → gridTime g k ≤ 3 * Real.log m.im →
      k ≤ min §τ n ∧ (§D[k]).J 0 ≤ B (gridTime g k) / 2 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk hs
      have hi : ∀ j < k, j ≤ min §τ n ∧ (§D[j]).J 0 ≤ B (gridTime g j) / 2 := fun j hj =>
        ih j hj (by omega) ((hmono j k hj.le).trans hs)
      have hkτ := hrm_tau h𝔪1 hY hcg hm hgap hT hη hcmp hbranch hbq hBpos hK hK0 hmesh1 hBs0
        hCb hBf hdMf hbMf hk hi hs
      refine ⟨hkτ, ?_⟩
      obtain ⟨-, hroot, -, -⟩ := hrm_at h𝔪1 hcg hm hgap hη hcmp hkτ
      exact (hrm_JX (q := §p[k]) hγ hY hroot B (hBpos _)).1 fun x =>
        hrm_Xk h𝔪1 hY hcg hm hgap hl4 hT hη0 hη hηθ hcmp hinj hbranch hfour hBpos hB25 hph1
          hph2 hsθ hmesh1 hexp hmax hmax' hch hball hcube hKx hrem hX0f hkτ hs
          (fun j hj => (hi j hj).2) x
  intro k hk hs
  obtain ⟨hkτ, hJ⟩ := hind k hk hs
  obtain ⟨hsome, h1, ⟨h2, h3⟩, h4, h5⟩ := hcmp k hkτ
  obtain ⟨hI1, hI2⟩ := hrm_ints h𝔪1 hY hcg hm hgap hT hη hcmp hbranch hbq hBpos hK hK0 hmesh1
    hBs0 hCb hBf hdMf hbMf (fun j hj => hind j (by omega) ((hmono j k hj.le).trans hs)) hs
  have hs0 := ((highRatioSteps_time g).1 k).1
  obtain ⟨e1, e2, e3⟩ := hεc (gridTime g k) hs0 hs
  have hm' : (§D[k]).m = K := hK
  have hε : (§D[k]).J 0 / (§D[k]).m ≤ B (gridTime g k) / K / 2 := by
    rw [hm', div_right_comm]
    exact div_le_div_of_nonneg_right hJ hK0.le
  have hε0 : 0 ≤ (§D[k]).J 0 / (§D[k]).m := by
    rw [hm']
    exact div_nonneg (hrm_J_nonneg hγ hY _ _) hK0.le
  have hb : bQty (§D[k]) ≤ m.im ^ (-(1 / 2 : ℝ)) * (1 + Real.log m.im) ^ 6 *
      Real.exp (-(0.02 : ℝ) * gridTime g k) := by
    obtain ⟨-, -, hmarg, -⟩ := hrm_at h𝔪1 hcg hm hgap hη hcmp hkτ
    have hsT : gridTime g k ≤ CT * Real.log 𝔪 := ((highRatioSteps_time g).1 k).2.trans hT
    obtain ⟨U, hBS, hνp⟩ := hbranch §p[k] §ν[k] hs0 hsT hmarg
    have hbk := hbq _ U _ hBS
    simp only [branchCl, hνp] at hbk
    have hsq : Real.sqrt ((§D[k]).J 0 / K) ≤ (B (gridTime g k) / K / 2) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_sqrt (hm' ▸ hε)
    have hC0 : 0 ≤ Cb * (1 + Real.log 𝔪) := by
      have := Real.log_nonneg h𝔪1
      positivity
    exact hbk.trans ((mul_le_mul_of_nonneg_left hsq hC0).trans e2)
  exact ⟨hsome, h1, h2, h3, h4, h5, hJ, hε.trans e1, hb, hI1, hI2, fun h => hε.trans (e3 h)⟩

end Core

/-- §13.3 in the high ratio `(log 𝔪)² < |E|/η` up to `s₁ = 3 log Y`, on the grid: with the
barrier `B = B_* + 4KΛ^{−7/2}φ(s − s_{**})`, `K = 𝔪/Y`, `Λ = log 𝔪`, and the tolerances
`d_M = C_dΛ^{−3/4}`, `b_M = 100Λ^{−7/3}`, the successful history fails with probability at most
`𝔪^{−D_*}`. -/
theorem cl_highRatio (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ Ca Bs sss Ce : ℝ, 0 < Ca ∧ 0 < Bs ∧ 0 ≤ sss ∧ 0 < Ce ∧
    ∀ CL DS CT aρ : ℝ, 4 ≤ CL → 0 < DS → 0 < CT → CT ≤ 7 → 19 ≤ aρ →
    ∃ Cs Cd Ag 𝔪₀ : ℝ, 0 < Cs ∧ 0 < Cd ∧ ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    Real.log 𝔪 ^ 2 < |E| / ((E : ℂ) + ((1 / 𝔪 : ℝ) : ℂ) * m).im →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ CT * Real.log 𝔪 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    let Λ := Real.log 𝔪
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let B := hiBarrier Bs (𝔪 / m.im) Λ sss
    let dM := Cd * Λ ^ (-(3 / 4 : ℝ))
    let bM := 100 * Λ ^ (-(7 / 3 : ℝ))
    let Δ := dM + Real.sqrt ((bM + 𝔪 ^ (-(1 / 3 : ℝ))) * Λ)
    (gridMeasure P).real (HiGood (l := l) (Ωs := Ωs) E 𝔪 ρ Ca Cs Δ dM bM Ce m g B)ᶜ ≤
      𝔪 ^ (-DS) := by
  have hc : 0 < min 1 cg := lt_min one_pos hcg
  have hCa1 : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hc]
    linarith [min_le_left 1 cg]
  -- the absolute constants: (13.15) at `θ = 1/150`, the comparison, the barrier
  obtain ⟨δθ, sθ, Cθ, 𝔪θ, hδθ, hinj⟩ := cl_inj cg Cg aE hcg haE (1 / 150) (by norm_num)
  obtain ⟨Ca, hCa, hcmp⟩ := cl_comparison aE cg Cg haE hcg hCg
  obtain ⟨Cφ, hCφ, hbar⟩ := hiBarrier_facts
  obtain ⟨𝔪r, hscale⟩ := hiRatio_scales aE haE
  obtain ⟨CF, 𝔪f, hCF, hnode0⟩ := hiNode0 aE haE
  set Bs : ℝ := 192 * max Cθ 1 with hBsdef
  set sss : ℝ := max sθ 0 + 1 with hsssdef
  have hBs : 0 < Bs := by positivity
  have hsss : 0 ≤ sss := by positivity
  have hCθ : 128 * Cθ ≤ Bs := by
    have h1 := le_max_left Cθ 1
    have h2 : (0 : ℝ) ≤ max Cθ 1 := le_trans zero_le_one (le_max_right _ _)
    rw [hBsdef]
    linarith
  refine ⟨Ca, Bs, sss, 15 * Real.exp (3 * sss / 5), hCa, hBs, hsss, by positivity, ?_⟩
  intro CL DS CT aρ hCL hDS hCT hCT7 haρ
  -- the constants after `C_L, D_*, C_T, a_ρ`
  obtain ⟨C₄, hC₄, hfour⟩ := cl_fourth (4 / min 1 cg) (2 * CL + 10) hCa1 (by linarith)
  obtain ⟨δ₄, hδ₄, hfour'⟩ := hfour (1 / 64) (by norm_num)
  obtain ⟨Cb, hCb, hbq⟩ := bQty_le (4 / min 1 cg) (2 * CL + 10) hCa1 (by linarith)
  obtain ⟨Cs, δ₀, Ag₀, 𝔪c, hCs, hδ₀, hcmp'⟩ :=
    hcmp CL (DS + 1) CT aρ hCL (by linarith) hCT hCT7 haρ
  obtain ⟨𝔪b, -, hbranch⟩ := comparisonNode_branch aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨C₁, A₁, 𝔪e, hC₁, hA₁, hexp⟩ :=
    highRatioSteps_expand aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  obtain ⟨𝔪s, hmeas⟩ := hiStep_measurable aE cg Cg CL CT aρ haE hcg hCL hCT7 haρ
  have hC₁0 : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  set κ : ℝ := C₁ * (1 + Cφ) ^ 3 / Bs with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set M : ℝ := 2 * CL + DS + 3 with hM
  have hM0 : 0 < M := by linarith
  set ε₀ : ℝ := min (min δ₀ (min 1 cg / (8 * Cs))) (δθ / (3 * Cs)) with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (lt_min hδ₀ (by positivity)) (by positivity)
  set c₀ : ℝ := min aE 1 / (4 * Real.pi) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  -- the thresholds on `𝔪`
  have hev : ∀ᶠ 𝔪 : ℝ in Filter.atTop,
      (𝔪θ ≤ 𝔪 ∧ 𝔪c ≤ 𝔪 ∧ 𝔪b ≤ 𝔪 ∧ 𝔪e ≤ 𝔪 ∧ 𝔪s ≤ 𝔪 ∧ 𝔪r ≤ 𝔪 ∧ 𝔪f ≤ 𝔪) ∧
      (32 ≤ 𝔪 ∧ 98304 * κ ^ 2 ≤ 𝔪 ∧ 4096 * C₁ ^ 4 ≤ 𝔪 ∧ 2 * C₁ ≤ 𝔪 ∧
        1 ≤ Real.log 𝔪 ∧ 1 / c₀ ≤ Real.log 𝔪) ∧
      (100 * Cb * Real.log 𝔪 ^ (-(3 / 4 : ℝ)) ≤ ε₀ / 2 ∧
        100 * Real.log 𝔪 ^ (-(4 / 3 : ℝ)) ≤ ε₀ ^ 2 / 8 ∧
        1 * (Real.log 𝔪 ^ (1 : ℝ) / 𝔪 ^ (1 / 3 : ℝ)) ≤ ε₀ ^ 2 / 8) ∧
      (10 * Bs * Real.exp (10 * sss) * (Real.log 𝔪 ^ (9 / 2 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 4 ∧
        32 * Real.exp 10 * (Real.log 𝔪 ^ (57 / 10 : ℝ) / 𝔪 ^ (2 / 5 : ℝ)) ≤ 1 ∧
        16 * CF * Real.exp (10 * sss) *
          ((1 + Real.log (Real.log 𝔪)) * Real.log 𝔪 ^ (-(1 / 2 : ℝ))) ≤ 1 ∧
        16 * Bs * (Real.log 𝔪 ^ (4 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ δ₄ ^ 3 ∧
        128 * Real.log 𝔪 ^ (-(1 / 2 : ℝ)) ≤ δ₄ ^ 3) ∧
      (Bs * (Real.log 𝔪 ^ (6 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        4 * Real.exp (3 * sss / 5) * Real.log 𝔪 ^ (-(3 / 10 : ℝ)) ≤ 1 ∧
        4 * Cb ^ 2 * Bs * (Real.log 𝔪 ^ (7 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        32 * Cb ^ 2 * Real.exp (3 * sss / 5) * Real.log 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 1 ∧
        Bs * (Real.log 𝔪 ^ (7 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        Bs * (Real.log 𝔪 ^ (13 / 2 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1) ∧
      ((7168 * C₄ * M) ^ 3 * Bs * (Real.log 𝔪 ^ (7 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1 ∧
        32768 * C₄ * M * Real.log 𝔪 ^ (-(1 / 6 : ℝ)) ≤ 1 ∧
        512 * κ * (Real.log 𝔪 ^ (1 : ℝ) / 𝔪 ^ (1 : ℝ)) ≤ 1) := by
    have hL := Real.tendsto_log_atTop
    filter_upwards [Filter.eventually_ge_atTop 𝔪θ, Filter.eventually_ge_atTop 𝔪c,
      Filter.eventually_ge_atTop 𝔪b, Filter.eventually_ge_atTop 𝔪e,
      Filter.eventually_ge_atTop 𝔪s, Filter.eventually_ge_atTop 𝔪r,
      Filter.eventually_ge_atTop 𝔪f, Filter.eventually_ge_atTop 32,
      Filter.eventually_ge_atTop (98304 * κ ^ 2), Filter.eventually_ge_atTop (4096 * C₁ ^ 4),
      Filter.eventually_ge_atTop (2 * C₁), hL.eventually_ge_atTop 1,
      hL.eventually_ge_atTop (1 / c₀),
      highRatioSteps_logNeg (100 * Cb) (3 / 4) (ε₀ / 2) (by norm_num) (by positivity),
      highRatioSteps_logNeg 100 (4 / 3) (ε₀ ^ 2 / 8) (by norm_num) (by positivity),
      highRatioSteps_logPow 1 1 (1 / 3) (ε₀ ^ 2 / 8) (by norm_num) (by positivity),
      highRatioSteps_logPow (10 * Bs * Real.exp (10 * sss)) (9 / 2) 1 4 (by norm_num) (by norm_num),
      highRatioSteps_logPow (32 * Real.exp 10) (57 / 10) (2 / 5) 1 (by norm_num) (by norm_num),
      highRatioSteps_logLog (16 * CF * Real.exp (10 * sss)) (1 / 2) 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow (16 * Bs) 4 1 (δ₄ ^ 3) (by norm_num) (by positivity),
      highRatioSteps_logNeg 128 (1 / 2) (δ₄ ^ 3) (by norm_num) (by positivity),
      highRatioSteps_logPow Bs 6 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logNeg (4 * Real.exp (3 * sss / 5)) (3 / 10) 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow (4 * Cb ^ 2 * Bs) 7 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logNeg (32 * Cb ^ 2 * Real.exp (3 * sss / 5)) (1 / 2) 1 (by norm_num)
        (by norm_num),
      highRatioSteps_logPow Bs 7 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow Bs (13 / 2) 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow ((7168 * C₄ * M) ^ 3 * Bs) 7 1 1 (by norm_num) (by norm_num),
      highRatioSteps_logNeg (32768 * C₄ * M) (1 / 6) 1 (by norm_num) (by norm_num),
      highRatioSteps_logPow (512 * κ) 1 1 1 (by norm_num) (by norm_num)]
      with 𝔪 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
        h24 h25 h26 h27 h28 h29 h30
    exact ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h13⟩, ⟨h14, h15, h16⟩,
      ⟨h17, h18, h19, h20, h21⟩, ⟨h22, h23, h24, h25, h26, h27⟩, ⟨h28, h29, h30⟩⟩
  obtain ⟨𝔪N, hN⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Cs, 100 * Cb, max Ag₀ 0 + 8 * A₁ + 2 * DS + 20, 𝔪N, hCs, by positivity, ?_⟩
  intro 𝔪 h𝔪 l _ hl hlC E hE m hm hgap hhi n Ωs _ P _ g hT hmesh
  obtain ⟨⟨h𝔪θ, h𝔪c, h𝔪b, h𝔪e, h𝔪s, h𝔪r, h𝔪f⟩, ⟨h𝔪32, h𝔪κ, h𝔪C₁, h𝔪C₁', hΛ1, hΛc⟩,
    ⟨hTa, hTb, hTc⟩, ⟨hTd, hTe, hTf, hTg, hTh⟩, ⟨hTi, hTj, hTk, hTl, hTm, hTn⟩,
    ⟨hTo, hTp, hTq⟩⟩ := hN 𝔪 h𝔪
  intro Λ ρ B dM bM Δ
  -- the scales
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hγ : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hγ1 : 1 / 𝔪 ≤ 1 := by rw [div_le_one h𝔪0]; exact h𝔪1
  have hY : 0 < m.im := by
    have h := hm.1
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul] at h
    exact pos_of_mul_pos_right h hγ.le
  have hΛ : Λ = Real.log 𝔪 := rfl
  have hΛ0 : 0 < Λ := by linarith
  obtain ⟨hYlo, hYu, -⟩ := hscale 𝔪 h𝔪r l hl E hE m hm hhi
  have hY1 : 1 ≤ m.im := by
    refine le_trans ?_ hYlo
    have := mul_le_mul_of_nonneg_left hΛc hc₀0.le
    rwa [mul_one_div_cancel hc₀0.ne'] at this
  set K : ℝ := 𝔪 / m.im with hKdef
  have hK0 : 0 < K := by positivity
  have hK : 1 / (1 / 𝔪 * m.im) = K := by rw [hKdef]; field_simp
  -- the sites
  set V : ℝ := (l : ℝ) ^ 2 with hV
  have hl1 : 𝔪 ≤ (l : ℝ) := le_trans (le_self_pow₀ h𝔪1 (by norm_num)) hl
  have hV𝔪 : 𝔪 ≤ V := hl1.trans (le_self_pow₀ (h𝔪1.trans hl1) (by norm_num))
  have hV1 : 1 ≤ V := h𝔪1.trans hV𝔪
  have hV0 : 0 < V := by linarith
  have hVC : V ≤ 𝔪 ^ (2 * CL) := by
    have h2 : (l : ℝ) ^ 2 ≤ (𝔪 ^ CL) ^ 2 := pow_le_pow_left₀ (by positivity) hlC 2
    rw [hV]
    refine h2.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
    ring_nf
  have hcard : (Fintype.card (Site l) : ℝ) = V := by
    rw [hV]; simp [Fintype.card_prod, ZMod.card, sq]
  -- the mesh
  set Ag : ℝ := max Ag₀ 0 + 8 * A₁ + 2 * DS + 20 with hAg
  have hAg0 : 0 ≤ max Ag₀ 0 := le_max_right _ _
  have hmeshV : g.mesh ≤ V ^ (-Ag) := hmesh
  have hmesh₀ : g.MeshCond ((l : ℝ) ^ 2) Ag₀ :=
    hmeshV.trans (Real.rpow_le_rpow_of_exponent_le hV1 (by linarith [le_max_left Ag₀ 0]))
  have hmesh1 : g.mesh ≤ 1 :=
    hmeshV.trans (Real.rpow_le_one_of_one_le_of_nonpos hV1 (by linarith))
  have hmesh0 : 0 ≤ g.mesh := (hrm_grid g).2.1
  -- the tolerances
  have hdM0 : 0 ≤ dM := by positivity
  have hbM0 : 0 ≤ bM := by positivity
  have hΔε : Δ ≤ ε₀ := hrm_Δ h𝔪0 hΛ1 hε₀0 hTa hTb hTc
  have hΔ0 : 0 ≤ Δ := by positivity
  have hη0 : 0 ≤ Cs * Δ := by positivity
  have hη : Cs * Δ ≤ min 1 cg / 8 := by
    have h := hΔε.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hηθ : 3 * (Cs * Δ) ≤ δθ := by
    have h := hΔε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hΔδ : Δ ≤ δ₀ := hΔε.trans ((min_le_left _ _).trans (min_le_left _ _))
  -- the barrier
  have hb := hbar Bs K Λ sss hBs hK0 hΛ0
  dsimp only at hb
  obtain ⟨hBc, hBlo, hφ, hB25, hB999, hBj⟩ := hb
  have hBpos : ∀ s, 0 < B s := fun s => lt_of_lt_of_le hBs (hBlo s)
  have hBdiff : ∀ s, DifferentiableAt ℝ B s := fun s => hBc.differentiable (by norm_num) s
  have hN1 := hrm_N1 (Bs := Bs) (sss := sss) h𝔪0 hΛ0 hY hYu
    (by rw [Real.rpow_one] at hTd; exact hTd)
  have hph1 := hrm_ph1 hK0 hΛ0 hBs hφ hB999 hN1
  have hN2 := hrm_N2 h𝔪0 hΛ0 hY hYu hTe
  have hph2 := hrm_ph2 (sss := sss) hK0 hΛ1 hBs hsss hCθ hφ hN2
  have hsθ : sθ ≤ sss - 1 := by rw [hsssdef]; linarith [le_max_left sθ 0]
  have hBf := hrm_Bf (Bs := Bs) (sss := sss) hK0 hΛ0 hφ
  have hdMf := hrm_dM h𝔪0 hΛ1 hY1 hYu hBs.le hCb.le (by rw [Real.rpow_one] at hTn; exact hTn)
  have h6 : Bs * Λ ^ 6 ≤ 𝔪 := by
    rw [Real.rpow_ofNat, Real.rpow_one, mul_div_assoc', div_le_one h𝔪0] at hTi; exact hTi
  have h7 : 4 * Cb ^ 2 * Bs * Λ ^ 7 ≤ 𝔪 := by
    rw [Real.rpow_ofNat, Real.rpow_one, mul_div_assoc', div_le_one h𝔪0] at hTk; exact hTk
  have h7' : Bs * Λ ^ 7 ≤ 𝔪 := by
    rw [Real.rpow_ofNat, Real.rpow_one, mul_div_assoc', div_le_one h𝔪0] at hTm; exact hTm
  have hbMf := hrm_bM h𝔪0 hΛ1 hY1 hYu hBs.le h6
  have hεc := hrm_eps h𝔪0 hΛ1 hY1 hYu hBs hsss hCb.le hφ h6 hTj h7 hTl h7'
  -- the start
  have hX0f : (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).J 0 / B 0 ≤ 1 / 64 := by
    have h0 := hnode0 𝔪 h𝔪f l hl E hE m hm hhi
    dsimp only at h0
    have hm0 : (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m = K := hK
    rw [hm0] at h0
    have hc0 : 0 ≤ CF * (1 + Real.log (Real.log 𝔪)) / Real.log 𝔪 ^ 4 := by
      have := Real.log_nonneg hΛ1
      positivity
    exact hrm_X0 hK0 hΛ0 hBs hsss hc0 hφ h0 (hrm_N3 hΛ0 hTf)
  -- (13.15) at `θ = 1/150`, the branches, (13.17) and (13.9)
  have hinj' := hinj 𝔪 h𝔪θ l hl E hE m hm hgap
  dsimp only at hinj'
  have hinj'' : ∀ (s : ℝ) (d : RespData l), (∀ x, 0 < d.mass x) →
      (∀ a b, d.mass a * d.P a b = d.mass b * d.P b a) → (∀ a b, 0 ≤ d.P a b) →
      (∀ a, ∑ b, d.P a b = 1) →
      (∀ x, (1 - δθ) * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m * Real.exp (-s)) ≤
          d.mass x ∧
        d.mass x ≤ (1 + δθ) * ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m * Real.exp (-s))) →
      LoewnerLe ((1 - δθ) • refL (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) s) d.Lap →
      LoewnerLe d.Lap ((1 + δθ) • refL
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
        ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
          (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) s) →
      sθ ≤ s → 𝔪 * Real.exp (s / 2) / m.im ^ (3 / 2 : ℝ) ≤ l →
      ∀ f : Site l → ℝ,
        ∑ x, d.mass x * f x * ∑ b, d.P x b * f b ≤ 1 / 150 * (∑ x, d.mass x * f x ^ 2) +
          (if s ≤ 2 * Real.log (Real.log 𝔪) then 𝔪 ^ (0.6 : ℝ) else Cθ) *
            (∑ x, d.mass x * |f x|) ^ 2 :=
    fun s d h1 h2 h3 h4 h5 h6 h7 h8 h9 f => (hinj' s d h1 h2 h3 h4 h5 h6 h7 h8 h9 f).1
  have hbranch' : ∀ (p : (Site l → ℝ) × ℝ) (ν₀ : Site l → ℂ), 0 ≤ p.2 →
      p.2 ≤ CT * Real.log 𝔪 → comparisonNode_margin E 𝔪 cg m p ν₀ →
      ∃ U : Set ((Site l → ℝ) × ℝ),
        BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪
          (fun q => (contStep E (1 / 𝔪) ρ q ν₀).getD 0) U p ∧
        (contStep E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ := fun p ν₀ h1 h2 h3 => by
    have h := hbranch 𝔪 h𝔪b l hl hlC E hE m hm hgap p ν₀ h1 h2 h3
    dsimp only at h
    exact ⟨_, h.1, h.2.1⟩
  have hδ4 : ∀ s, (1 + Real.log 𝔪) * (B s / K) ^ (1 / 3 : ℝ) ≤ δ₄ := fun s => by
    have h1 : B s / K ≤ Bs / K + 8 * Λ ^ (-(7 / 2 : ℝ)) := by
      have h := hBf s
      have h2 := highRatioSteps_minExp (s - sss)
      have h3 : 0 ≤ 8 * Λ ^ (-(7 / 2 : ℝ)) := by positivity
      have := mul_le_mul_of_nonneg_left h2 h3
      linarith
    have h2 := hrm_N4 h𝔪0 hΛ1 hY hYu hBs.le hδ₄
      (by rw [Real.rpow_one] at hTg; exact hTg) hTh
    refine le_trans ?_ h2
    have := hBpos s
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h1 (by norm_num))
      (by positivity)
  have hfour'' : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ) (x : Site l),
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
      (branchCl E (1 / 𝔪) m.im ν p).J 0 ≤ B p.2 →
      (gen (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν B x p' : ℂ)) p).re ≤
          -(1 + deriv B p.2 / B p.2) * fourthX E (1 / 𝔪) m.im ν B x p +
            6 * (∑ i, (branchCl E (1 / 𝔪) m.im ν p).mass i *
              (branchCl E (1 / 𝔪) m.im ν p).D i x *
              ∑ k, (branchCl E (1 / 𝔪) m.im ν p).P i k *
                (branchCl E (1 / 𝔪) m.im ν p).D k x) / B p.2 + 1 / 64 ∧
        ∑ j, ‖noiseCoef (1 / 𝔪) (fun p' => (fourthX E (1 / 𝔪) m.im ν B x p' : ℂ)) p j‖ ^ 2 ≤
          C₄ * (B p.2 / K) ^ (1 / 3 : ℝ) := fun ν U p x hS hJ => by
    have hm' : (branchCl E (1 / 𝔪) m.im ν p).m = K := hK
    have h := hfour' l E (1 / 𝔪) m.im 𝔪 ν U p B x hS (hBpos _) (hBdiff _) hJ
      (by rw [hm']; exact hδ4 p.2)
    dsimp only at h
    rw [hm'] at h
    exact h
  have hbq' : ∀ (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (U : Set ((Site l → ℝ) × ℝ))
      (p : (Site l → ℝ) × ℝ),
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪 ν U p →
      bQty (branchCl E (1 / 𝔪) m.im ν p) ≤ Cb * (1 + Real.log 𝔪) *
        Real.sqrt ((branchCl E (1 / 𝔪) m.im ν p).J 0 / K) := fun ν U p hS => by
    have hm' : (branchCl E (1 / 𝔪) m.im ν p).m = K := hK
    have h := hbq l E (1 / 𝔪) m.im 𝔪 ν U p hS
    rw [hm'] at h
    exact h
  have hexp' := hexp 𝔪 h𝔪e l hl hlC E hE m hm hgap hY1 n Ωs g hT B Bs Cφ hBs hCφ.le hBc hBlo hBj
  dsimp only at hexp'
  have hKx : 0 ≤ κ * V ^ A₁ := by positivity
  have hrem := hrm_rem (CT := CT) h𝔪1 hV𝔪 hΛ1 hκ0 (by linarith : A₁ + 1 ≤ Ag / 2) hmeshV hCT.le
    hCT7 (by rw [Real.rpow_one, Real.rpow_one] at hTq; exact hTq)
  -- the stop of §13.3 and the comparison claim at it
  have hτ : IsStopIdx (ι := Site l) 0 (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM) :=
    hiStop_isStopIdx E (1 / 𝔪) ρ m g B dM bM
  have hstop : ∀ j, MeasurableSet[gridPast j] {ω : GridSpace (Site l) n Ωs |
      j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n} := by
    intro j
    have h := (hτ j).compl
    rw [Nat.zero_add] at h
    by_cases hj : j < n
    · convert h using 1
      ext ω
      simp [hj]
    · have he : {ω : GridSpace (Site l) n Ωs |
          j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n} = ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        exact (min_le_right _ _).trans (not_lt.mp hj)
      rw [he]
      exact @MeasurableSet.empty _ (gridPast j)
  have hcl := hcmp' 𝔪 h𝔪c l hl hlC E hE m hm hgap dM bM hdM0 hbM0 hΔδ n Ωs P g hT hmesh₀
    (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM) hτ
    (fun ω k hk => (hiStop_prefix E (1 / 𝔪) ρ m g B hdM0 hbM0 ω).1 k hk)
  dsimp only at hcl
  obtain ⟨S0, hS0, hS0e⟩ := hrm_ex hcl
  -- the scalar maximal inequality for `±` the stopped first-order coefficient
  have hpred := hmeas 𝔪 h𝔪s l hl hlC E hE m hm hgap n Ωs g hT B
  dsimp only at hpred
  obtain ⟨σ2, hσ2def⟩ : ∃ σ2 : ℝ, σ2 = C₄ * (CT * Λ * (Bs / K) ^ (1 / 3 : ℝ) +
      (8 * Λ ^ (-(7 / 2 : ℝ))) ^ (1 / 3 : ℝ) *
        (Real.exp (1 / 3 * (3 / 5)) * (1 / (1 / 3 * 10) + 1 / (1 / 3 * (3 / 5))))) := ⟨_, rfl⟩
  have hσ2 : 0 < σ2 := by rw [hσ2def]; positivity
  have hcapω : ∀ (x : Site l) (ω : GridSpace (Site l) n Ωs),
      ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j * ∑ y, (if j <
        min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n then
          hiStep_linProc E 𝔪 cg ρ m g B x j ω else 0) y ^ 2 ≤ σ2 := fun x ω => by
    rw [hσ2def]
    exact hrm_cap (ω := ω) h𝔪1 hT hbranch' hfour'' hBpos hK0 hmesh1 hBs.le hBf hC₄.le hdM0
      hbM0 x
  have hsig : 512 * σ2 * M * Λ ≤ 1 := by
    rw [hσ2def]
    exact hrm_sig h𝔪0 hΛ1 hY hYu hBs.le hC₄ hCT7 hM0
      (by rw [Real.rpow_ofNat, Real.rpow_one, mul_assoc] at hTo; exact hTo) hTp
  have htail := hrm_tail h𝔪0 hΛ1 hσ2 hVC hsig
  obtain ⟨S1, hS1, hS1'⟩ : ∃ S : Site l → Set (GridSpace (Site l) n Ωs),
      (∀ x, (gridMeasure P).real (S x) ≤
        Real.exp (-(1 / 16) ^ 2 / (2 * Real.sqrt σ2 ^ 2))) ∧
      ∀ ω, (∀ x, ω ∉ S x) → ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
        Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if j <
          min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n then
            hiStep_linProc E 𝔪 cg ρ m g B x j ω else 0) y * drawAt ω j y < 1 / 16 := by
    refine ⟨_, fun x => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (grid_scalar_maximal P g hγ (fun j ω => if j <
        min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n then
          hiStep_linProc E 𝔪 cg ρ m g B x j ω else 0)
        (fun j => Measurable.ite (hstop j) ((hpred x j).1) measurable_const)
        (fun _ _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl)
        (fun _ _ _ => rfl) (Real.sqrt_pos.2 hσ2) (by norm_num)
        (fun ω => by rw [Real.sq_sqrt hσ2.le]; exact hcapω x ω)), ?_⟩
    intro ω hω x i hi
    by_contra h
    exact hω x ⟨i, hi, not_lt.1 h⟩
  obtain ⟨S2, hS2, hS2'⟩ : ∃ S : Site l → Set (GridSpace (Site l) n Ωs),
      (∀ x, (gridMeasure P).real (S x) ≤
        Real.exp (-(1 / 16) ^ 2 / (2 * Real.sqrt σ2 ^ 2))) ∧
      ∀ ω, (∀ x, ω ∉ S x) → ∀ (x : Site l), ∀ i ≤ n, ∑ j ∈ Finset.range i, (1 : ℝ) *
        Real.sqrt (g.stepVarN (1 / 𝔪) j) * ∑ y, (if j <
          min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n then
            -hiStep_linProc E 𝔪 cg ρ m g B x j ω else 0) y * drawAt ω j y < 1 / 16 := by
    refine ⟨_, fun x => ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      (grid_scalar_maximal P g hγ (fun j ω => if j <
        min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n then
          -hiStep_linProc E 𝔪 cg ρ m g B x j ω else 0)
        (fun j => Measurable.ite (hstop j) ((hpred x j).1.neg) measurable_const)
        (fun _ _ _ => 1) (fun _ => measurable_const) (fun _ _ _ => Or.inr rfl)
        (fun _ _ _ => rfl) (Real.sqrt_pos.2 hσ2) (by norm_num)
        (fun ω => by
          rw [Real.sq_sqrt hσ2.le]
          refine le_trans (le_of_eq ?_) (hcapω x ω)
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun y _ => ?_
          split_ifs <;> simp)), ?_⟩
    intro ω hω x i hi
    by_contra h
    exact hω x ⟨i, hi, not_lt.1 h⟩
  -- the chaos of the stopped second-order coefficient
  obtain ⟨S3, hS3, hS3e⟩ := hrm_exf (fun x => grid_quadChaos P g (γ := 1 / 𝔪) (h := κ * V ^ A₁)
    (r := 1 / 32) (by norm_num)
    (fun j ω => if j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n then
      hiStep_quadProc E 𝔪 cg ρ m g B x j ω else 0)
    (fun j => Measurable.ite (hstop j) ((hpred x j).2) measurable_const)
    (fun j ω a b => by
      by_cases hj : j < min (hiStop (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g B dM bM ω) n
      · simp only [hj, ↓reduceIte]
        by_cases hg : comparisonStep_good E 𝔪 cg ρ m g ω j
        · exact (hexp' x ω j hg).1 a b
        · simp only [hiStep_quadProc, hg, ↓reduceIte, Matrix.zero_apply, abs_zero]
          exact hKx
      · simp only [hj, ↓reduceIte, Matrix.zero_apply, abs_zero]
        exact hKx))
  simp only [hcard] at hS3
  -- the step ball and the cubic sum
  have hr₁0 : 0 < 1 / C₁ * V ^ (-A₁) := by positivity
  have hmr := hrm_ballMesh h𝔪1 hV𝔪 hC₁0 (by linarith : A₁ + 1 ≤ Ag) hmeshV h𝔪C₁'
  obtain ⟨S4, hS4, hS4e⟩ := hrm_ex (grid_stepBall (ι := Site l) (Ωs := Ωs) P g (1 / 𝔪) hr₁0 hmr)
  rw [hcard] at hS4
  have htc0 : 0 < V ^ (-(A₁ + 1)) := by positivity
  obtain ⟨S5, hS5, hS5e⟩ := hrm_ex (grid_cubeSum (ι := Site l) (Ωs := Ωs) P g (1 / 𝔪) htc0)
  rw [hcard] at hS5
  -- the step-variance sums
  obtain ⟨hs2, hs32⟩ := stepVar_sum_pow_le g hγ
  have hs2' : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ 2 ≤ V ^ (-Ag) := by
    refine hs2.trans (le_trans ?_ hmeshV)
    exact mul_le_of_le_one_left hmesh0 (pow_le_one₀ hγ.le hγ1)
  have hs32' : ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) ≤ V ^ (-(Ag / 2)) := by
    refine hs32.trans (le_trans (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.rpow_le_one hγ.le hγ1 (by norm_num))) ?_)
    calc Real.sqrt g.mesh ≤ Real.sqrt (V ^ (-Ag)) := Real.sqrt_le_sqrt hmeshV
      _ = V ^ (-(Ag / 2)) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hV0.le]; ring_nf
  have hs32'0 : 0 ≤ ∑ j ∈ Finset.range n, g.stepVarN (1 / 𝔪) j ^ (3 / 2 : ℝ) :=
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (highRatioSteps_stepVar g hγ.le j).1 _
  have hBch := hrm_chB (κ := κ) h𝔪1 hV𝔪 hDS.le (by linarith : 6 + 2 * A₁ + DS ≤ Ag) hs2' h𝔪κ
  have hBball := hrm_ballB h𝔪1 hV𝔪 hDS.le hC₁0 (by linarith : 2 + 4 * A₁ + DS ≤ Ag) hs2' h𝔪C₁
  have hBcube := hrm_cubeB (A₁ := A₁) h𝔪1 hV𝔪 hDS.le (by linarith : 6 + 2 * A₁ + 2 * DS ≤ Ag)
    hs32'0 hs32' h𝔪32
  have hBcmp := hrm_cmpB (DS := DS) (by linarith : (2 : ℝ) ≤ 𝔪)
  -- off the failure events the history is successful
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hsub : (HiGood (l := l) (Ωs := Ωs) E 𝔪 ρ Ca Cs Δ dM bM (15 * Real.exp (3 * sss / 5)) m g
      B)ᶜ ⊆ S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪ S4 ∪ S5 := by
    intro ω hω
    by_contra hS
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hS
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hS
    rw [hS0e] at h0
    rw [hS3e] at h3
    rw [hS4e] at h4
    rw [hS5e] at h5
    refine hω (hrm_core (Ca := Ca) (Ce := 15 * Real.exp (3 * sss / 5)) (K := K) h𝔪1 hY hcg hm
      hgap hl hT hη0 hη hηθ ?_ hinj'' hbranch' hfour'' hbq' hBpos hB25 hph1 hph2 hsθ hK hK0
      hmesh1 hBs.le hCb hBf hdMf hbMf (fun x k hg => hexp' x ω k hg) (hS1' ω h1) (hS2' ω h2)
      ?_ ?_ ?_ hKx hrem hX0f hεc)
    · intro k hk
      have h : ¬ _ := fun hh => h0 ⟨k, hk, hh⟩
      simp only [not_or, not_not, not_lt] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      exact ⟨Option.isNone_eq_false_iff.1 (Bool.eq_false_iff.2 h1), h2, h3, h4, h5⟩
    · intro x i hi
      by_contra h
      exact h3 x ⟨i, hi, not_lt.1 h⟩
    · intro j hj
      simp only [Set.mem_ofPred_eq, not_exists, not_le] at h4
      have h := h4 ⟨j, hj⟩
      rw [← gridTime_succ_sub g ⟨j, hj⟩] at h
      exact h
    · by_contra h
      exact h5 (not_lt.1 h)
  -- the union bound
  have hU : (gridMeasure P).real (S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪ S4 ∪ S5) ≤
      (gridMeasure P).real S0 + (∑ x, (gridMeasure P).real (S1 x)) +
        (∑ x, (gridMeasure P).real (S2 x)) + (∑ x, (gridMeasure P).real (S3 x)) +
        (gridMeasure P).real S4 + (gridMeasure P).real S5 := by
    have u := fun s t => measureReal_union_le (μ := gridMeasure (ι := Site l) P) s t
    have i1 := measureReal_iUnion_fintype_le (μ := gridMeasure (ι := Site l) P) S1
    have i2 := measureReal_iUnion_fintype_le (μ := gridMeasure (ι := Site l) P) S2
    have i3 := measureReal_iUnion_fintype_le (μ := gridMeasure (ι := Site l) P) S3
    have u5 := u (S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪ S4) S5
    have u4 := u (S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x)) S4
    have u3 := u (S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x)) (⋃ x, S3 x)
    have u2 := u (S0 ∪ (⋃ x, S1 x)) (⋃ x, S2 x)
    have u1 := u S0 (⋃ x, S1 x)
    linarith
  have hsc : ∀ (F : Site l → ℝ) (c : ℝ), (∀ x, F x ≤ c) → ∑ x, F x ≤ V * c := fun F c hF => by
    calc ∑ x, F x ≤ ∑ _x : Site l, c := Finset.sum_le_sum fun x _ => hF x
      _ = V * c := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  have hP1 := hsc _ _ hS1
  have hP2 := hsc _ _ hS2
  have hP3 := hsc _ _ hS3
  have hM : 0 < 𝔪 ^ (-DS) := by positivity
  calc (gridMeasure P).real (HiGood (l := l) (Ωs := Ωs) E 𝔪 ρ Ca Cs Δ dM bM
        (15 * Real.exp (3 * sss / 5)) m g B)ᶜ ≤
        (gridMeasure P).real (S0 ∪ (⋃ x, S1 x) ∪ (⋃ x, S2 x) ∪ (⋃ x, S3 x) ∪ S4 ∪ S5) :=
        measureReal_mono hsub
    _ ≤ 𝔪 ^ (-DS) := by linarith

end Anderson2D.Evol
