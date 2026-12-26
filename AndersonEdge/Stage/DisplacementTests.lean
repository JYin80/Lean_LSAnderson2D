module

public import AndersonEdge.Stage.DisplacementTest
public import AndersonEdge.Stage.StageNode
public import AndersonEdge.Stage.StepTest
public import AndersonEdge.Stage.UnitFrame
public import AndersonEdge.Stage.EdgeWarm
public import AndersonEdge.Stage.WarmRun

/-!
# The tests of the displacement moments along a stage (§18.2 [inw:12.2])
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory Filter
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Stage
open scoped Topology

noncomputable section

namespace AndersonEdge

/-! ### The root and the branch at a node -/

/-- The base matrices of the stage process are real symmetric. -/
private theorem displacementTests_realSym {l : ℕ} [NeZero l] {Ω κ : Type*} (Y : ℝ)
    (c : StageCorr l Ω κ) (ω : Ω) (j : ℕ) : RealSym (stageBase Y c ω j) := by
  have hS : ((∑ j' ∈ Finset.range j, stageCorrE c j' ω)ᵀ) =
      ∑ j' ∈ Finset.range j, stageCorrE c j' ω := by
    rw [transpose_sum]
    exact Finset.sum_congr rfl fun j' _ => (stageCorrE_isSymm' c j' ω).eq
  have hh : RealSym (hopping l) := Probe.realSym_hopping
  refine ⟨?_, fun x z => ?_⟩
  · refine hh.1.add (Matrix.IsHermitian.ext fun x z => ?_)
    have h1 := congrFun (congrFun hS x) z
    simp only [transpose_apply] at h1
    simp [Complex.conj_ofReal, h1]
  · simp [stageBase, hh.2]

/-- The analytic matrix is invariant under `(G, β) ↦ (Y⁻¹G, Y²β)`. -/
private theorem displacementTests_scale {l : ℕ} {Y : ℝ} (hY : Y ≠ 0)
    (G : Matrix (Site l) (Site l) ℂ) (β : ℝ) :
    analyticQ (((Y⁻¹ : ℝ) : ℂ) • G) (Y ^ 2 * β) = analyticQ G β := by
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  simp only [analyticQ, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp

/-- A positive solution of the scaled base data is a positive root of the base pencil. -/
private theorem displacementTests_unscale {l : ℕ} [NeZero l] {H0 : Matrix (Site l) (Site l) ℂ}
    {E γ Y : ℝ} (hY : 0 < Y) {p : (Site l → ℝ) × ℝ} {ν : Site l → ℂ}
    (h : RootState (Anderson2D.Stage.baseData H0 E γ Y p ν)) :
    IsPositiveRoot (respHam' H0 p.1) E (remVar γ p.2) ν := by
  obtain ⟨-, -, H, E', -, hν, hG⟩ := h
  have hY0 : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  set P := fieldPencil (respHam' H0 p.1) E (remVar γ p.2) ν with hP
  have hGd : (Anderson2D.Stage.baseData H0 E γ Y p ν).G = ((Y⁻¹ : ℝ) : ℂ) • P⁻¹ := rfl
  have hunit : IsUnit P.det := by
    by_contra hn
    have hz : (Anderson2D.Stage.baseData H0 E γ Y p ν).G = 0 := by
      rw [hGd, Matrix.nonsing_inv_apply_not_isUnit _ hn, smul_zero]
    have hGu : IsUnit (Anderson2D.Stage.baseData H0 E γ Y p ν).G.det := by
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

section

variable {l : ℕ} [NeZero l] {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- At a grid node of stage `j` where the field is within `1/4` of `m/Y` and `‖Q‖ ≤ 1/4`, the root
exists, the state is the base data of the root, and the hypotheses of the base step at the inverse
cap `4/3` hold at the variance `1/𝔪` and the shifted time `s + log(1/(𝔪γ))`. -/
theorem displacementTests_node (E 𝔪 γ 𝔟 ρ V : ℝ) (m : ℂ) (g : GridNodes n) {κ : Type}
    (c : StageCorr l (GridSpace (Site l) n Ωs) κ) (k : ℕ → ℕ) (ω : GridSpace (Site l) n Ωs)
    (j i : ℕ) (hk : StrictMono k) (h𝔪 : 0 < 𝔪) (hγ : 0 < γ) (hY : 0 < m.im) (h𝔟 : 1 < 𝔟)
    (hji : k j ≤ i) (hij : i < k (j + 1))
    (hfield : ∀ x, ‖(stageData E 𝔪 γ 𝔟 ρ m g c k ω i).ν x - m / (m.im : ℂ)‖ ≤ 1 / 4)
    (hQ : OpNormLe (analyticQ (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).G
      (stageData E 𝔪 γ 𝔟 ρ m g c k ω i).β) (1 / 4))
    (hVm : ‖m‖ + m.im + 2 / m.im ≤ V) :
    let H0 := stageBase m.im c ω (j + 1)
    let p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i)
    let p' : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + Real.log (1 / (𝔪 * γ)))
    let ν₀ := (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).getD 0
    let d := stageData E 𝔪 γ 𝔟 ρ m g c k ω i
    RealSym H0 ∧ IsPositiveRoot (respHam' H0 p'.1) E (remVar (1 / 𝔪) p'.2) ν₀ ∧
      InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p') (4 / 3) ∧
      FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p') V ∧
      d = baseData H0 E 𝔪 γ m.im p ν₀ ∧ InvBound d (4 / 3) ∧ RootState d ∧
      (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome := by
  intro H0 p p' ν₀ d
  have hk0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le j)).trans hji)
  have hlj : lastJoin k i = j := by
    unfold lastJoin
    rw [Nat.findGreatest_eq_iff]
    refine ⟨(hk.le_apply).trans hji, fun _ => hji, fun j' hj' _ h => ?_⟩
    exact absurd (hij.trans_le ((hk.monotone (Nat.succ_le_of_lt hj')).trans h)) (lt_irrefl _)
  have hd : d = baseData H0 E 𝔪 γ m.im p ν₀ := by
    simp only [d, stageData, hk0, ↓reduceIte, hlj, H0, p, ν₀]
  have hd' : d = Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p' ν₀ :=
    hd.trans (baseData_shift h𝔪 hγ H0 E m.im (gridX g γ i ω) (gridTime g i) ν₀)
  have hdν : ∀ x, d.ν x = ν₀ x / (m.im : ℂ) := fun x => by rw [hd]; rfl
  have hfield' : ∀ x, ‖ν₀ x / (m.im : ℂ) - m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x => by
    rw [← hdν]
    exact hfield x
  have hsome : (stageRoot E 𝔪 γ 𝔟 ρ m g c k ω i).isSome :=
    displacement_isSome (m := m) hY (Δ := 1 / 4) (by norm_num) hfield'
  have hRS : RootState d := (stage_rootState E 𝔪 γ 𝔟 ρ m g c k hk hγ h𝔪 hY h𝔟 ω).2 i
    ((hk.monotone (Nat.zero_le j)).trans hji) hsome
  have hroot : IsPositiveRoot (respHam' H0 p'.1) E (remVar (1 / 𝔪) p'.2) ν₀ := by
    have h1 := hRS
    rw [hd'] at h1
    exact displacementTests_unscale hY h1
  set P := fieldPencil (respHam' H0 p'.1) E (remVar (1 / 𝔪) p'.2) ν₀ with hP
  have hQ' : OpNormLe (analyticQ P⁻¹ (remVar (1 / 𝔪) p'.2)) (1 / 4) := by
    have h1 : d.G = ((m.im⁻¹ : ℝ) : ℂ) • P⁻¹ := by rw [hd']; rfl
    have h2 : d.β = m.im ^ 2 * remVar (1 / 𝔪) p'.2 := by rw [hd']; rfl
    have h3 : OpNormLe (analyticQ d.G d.β) (1 / 4) := hQ
    rwa [h1, h2, displacementTests_scale hY.ne'] at h3
  obtain ⟨hdet, hop⟩ := stp_invCap hQ'
  have hγ' : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪
  have hβ : 0 < remVar (1 / 𝔪) p'.2 := mul_pos hγ' (Real.exp_pos _)
  have hinv : InvBound ⟨1 / (1 / 𝔪), remVar (1 / 𝔪) p'.2, P⁻¹, ν₀⟩ (4 / 3) := by
    refine (invBound_iff_opNormLe _ (4 / 3) ?_ ?_).mpr ⟨hdet, hop⟩
    · simp only [RespData.h]
      positivity
    · intro x
      exact hroot.2.2 x
  have hinvd : InvBound d (4 / 3) := by
    obtain ⟨hdet', hop'⟩ := stp_invCap (Q := analyticQ d.G d.β) hQ
    refine (invBound_iff_opNormLe d (4 / 3) ?_ ?_).mpr ⟨hdet', hop'⟩
    · exact div_pos hRS.1 hRS.2.1
    · intro x
      obtain ⟨-, -, H, E', -, hν, -⟩ := hRS
      exact hν.2.2 x
  have hcap : ∀ x, ‖ν₀ x‖ + 1 / (ν₀ x).im ≤ V := by
    intro x
    have h1 := hfield' x
    have hYc : (m.im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
    have e : ν₀ x / (m.im : ℂ) - m / (m.im : ℂ) = (ν₀ x - m) / (m.im : ℂ) := by ring
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hY,
      div_le_iff₀ hY] at h1
    have h2 : ‖ν₀ x - m‖ ≤ m.im / 2 := by nlinarith
    have h3 : ‖ν₀ x‖ ≤ ‖m‖ + m.im / 2 := by
      have := norm_sub_norm_le (ν₀ x) m
      linarith
    have h4 : m.im / 2 ≤ (ν₀ x).im := by
      have := Complex.abs_im_le_norm (ν₀ x - m)
      rw [Complex.sub_im] at this
      have := (abs_le.1 (this.trans h2)).1
      linarith
    have h5 : 1 / (ν₀ x).im ≤ 2 / m.im := by
      rw [div_le_div_iff₀ (by linarith) hY]
      linarith
    linarith
  exact ⟨displacementTests_realSym m.im c ω (j + 1), hroot, hinv, hcap, hd, hinvd, hRS, hsome⟩

end

/-! ### Estimates used on the good set -/

/-- The length factor changes by at most `e^{(t'−t)/4}` between the times `t ≤ t'`. -/
private theorem displacementTests_capLen {𝔟 s₀ t t' : ℝ} (h : t ≤ t') :
    capLen 𝔟 s₀ t ≤ Real.exp ((t' - t) / 4) * capLen 𝔟 s₀ t' := by
  unfold capLen
  have he : (1 : ℝ) ≤ Real.exp ((t' - t) / 4) := Real.one_le_exp (by linarith)
  refine max_le ?_ ?_
  · exact le_trans he (le_mul_of_one_le_right (Real.exp_pos _).le (le_max_left _ _))
  · have : 𝔟 ^ dExp * Real.exp (-(t - s₀) / 4) =
        Real.exp ((t' - t) / 4) * (𝔟 ^ dExp * Real.exp (-(t' - s₀) / 4)) := by
      rw [mul_left_comm, ← Real.exp_add]
      ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le

/-- `V_j ≥ 0` for a state with `𝔪 > 0` and `β ≥ 0`. -/
private theorem displacementTests_V_nonneg {l : ℕ} [NeZero l] (d : RespData l) (hm : 0 < d.m)
    (hβ : 0 ≤ d.β)
    (R : ℝ) (j : ℕ) (x : Site l) : 0 ≤ displacementDrift_V R j d x := by
  have hmass : ∀ a, 0 ≤ d.mass a := fun a =>
    mul_nonneg (div_nonneg hβ hm.le) (sq_nonneg _)
  have hP : ∀ a b, 0 ≤ pKer d a b := fun a b =>
    mul_nonneg (hmass b) (div_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg hm.le (hmass a)) (hmass b)))
  have hpow : ∀ k a b, 0 ≤ (pKer d ^ k) a b := by
    intro k
    induction k with
    | zero =>
      intro a b
      rw [pow_zero, Matrix.one_apply]
      split_ifs <;> norm_num
    | succ k ih =>
      intro a b
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (ih a y) (hP y b)
  refine Finset.sum_nonneg fun z _ => mul_nonneg (hpow j x z) ?_
  rw [show (400 : ℕ) = 200 * 2 from rfl, pow_mul]
  exact sq_nonneg _

private theorem displacementTests_dist_le {l : ℕ} [NeZero l] (x z : Site l) :
    (torusDist x z : ℝ) ≤ l := by
  have h : torusDist x z ≤ l := by
    unfold torusDist cyclicDist
    exact max_le ((min_le_left _ _).trans (ZMod.val_lt _).le)
      ((min_le_left _ _).trans (ZMod.val_lt _).le)
  exact_mod_cast h

private theorem displacementTests_rDist {l : ℕ} [NeZero l] (d : RespData l) (hh : d.h ≤ 1) {R : ℝ}
    (hR : 1 ≤ R) (x z : Site l) : 0 ≤ rDist d R x z ∧ rDist d R x z ≤ l := by
  have h0 : 0 ≤ d.rho x z := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  refine ⟨div_nonneg h0 (by linarith), ?_⟩
  have h1 : d.rho x z ≤ l := by
    have := mul_le_mul (displacementTests_dist_le x z) (Real.sqrt_le_one.2 hh)
      (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
    rwa [mul_one] at this
  exact (div_le_self h0 hR).trans h1

/-- `V_j ≤ l^{400}` at a positive solution with `h ≤ 1` and `R ≥ 1`. -/
private theorem displacementTests_V_le {l : ℕ} [NeZero l] {d : RespData l} (hd : RootState d)
    (hh : d.h ≤ 1) {R : ℝ}
    (hR : 1 ≤ R) (j : ℕ) (x : Site l) :
    displacementDrift_V R j d x ≤ (l : ℝ) ^ (400 : ℕ) := by
  obtain ⟨hP, hrow, -⟩ := field_markov d hd
  have hmem : pKer d ∈ rowStochastic ℝ (Site l) :=
    mem_rowStochastic_iff_sum.2 ⟨hP, hrow⟩
  have hj := pow_mem hmem j
  calc displacementDrift_V R j d x ≤ ∑ z, (pKer d ^ j) x z * (l : ℝ) ^ (400 : ℕ) := by
        refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_
          (nonneg_of_mem_rowStochastic hj)
        have := displacementTests_rDist d hh hR x z
        exact pow_le_pow_left₀ this.1 this.2 _
    _ = (l : ℝ) ^ (400 : ℕ) := by
        rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hj, one_mul]

/-- A shorter length factor multiplies `V_j` by at most `c^{400}`. -/
private theorem displacementTests_V_scale {l : ℕ} [NeZero l] (d : RespData l) {R R' c : ℝ}
    (hR : 0 < R)
    (hR' : 0 < R') (hRR : R ≤ c * R') (j : ℕ) (x : Site l)
    (h0 : 0 ≤ displacementDrift_V R j d x) :
    displacementDrift_V R' j d x ≤ c ^ (400 : ℕ) * displacementDrift_V R j d x := by
  have e : displacementDrift_V R' j d x = (R / R') ^ (400 : ℕ) * displacementDrift_V R j d x := by
    unfold displacementDrift_V
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    have h1 : rDist d R' x z = R / R' * rDist d R x z := by
      unfold rDist
      field_simp
    rw [h1, mul_pow]
    ring
  rw [e]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (div_nonneg hR.le hR'.le) ?_ _) h0
  rwa [div_le_iff₀ hR']

/-- The grid step of `V_j` with the damping `200` and the change of length factor `100`: what is
left of the damping is `j + 100`. -/
private theorem displacementTests_step_real {j τ V ε a b0 b1 w gen lin chaos err : ℝ}
    (hτ : 0 ≤ τ) (hτ1 : 100 * τ ≤ 1) (ha0 : 0 ≤ a)
    (hexp : a = b0 + τ * gen + lin + chaos + err)
    (hgen : gen ≤ -(j + 200) * b0 + j * b1 + ε)
    (herr : err ≤ τ / V) (hsm : 100 * |a - b0| + 10 ^ 4 * τ * a ≤ 1 / V)
    (hw : w ≤ Real.exp (100 * τ) * a) :
    w ≤ b0 + τ * (-(j + 100) * b0 + j * b1) + lin + chaos + τ * (ε + 2 / V) := by
  have h1 : Real.exp (100 * τ) ≤ 1 + 100 * τ + (100 * τ) ^ 2 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := 100 * τ)
      (by rw [abs_of_nonneg (by linarith)]; exact hτ1)
    have := (abs_le.1 h).2
    linarith
  have h2 : w ≤ a + 100 * τ * b0 + τ * (1 / V) := by
    have h3 : w ≤ (1 + 100 * τ + (100 * τ) ^ 2) * a :=
      hw.trans (mul_le_mul_of_nonneg_right h1 ha0)
    have h4 : 100 * (a - b0) + 10 ^ 4 * τ * a ≤ 1 / V := by
      have := le_abs_self (a - b0)
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 hτ
    have e : (1 + 100 * τ + (100 * τ) ^ 2) * a =
        a + 100 * τ * b0 + τ * (100 * (a - b0) + 10 ^ 4 * τ * a) := by ring
    linarith
  have h6 := mul_le_mul_of_nonneg_left hgen hτ
  have e1 : τ * (1 / V) = τ / V := by ring
  have e2 : b0 + τ * (-(j + 100) * b0 + j * b1) + lin + chaos + τ * (ε + 2 / V) =
      b0 + τ * (-(j + 200) * b0 + j * b1 + ε) + lin + chaos + 100 * τ * b0 + τ / V + τ / V := by
    ring
  rw [e2]
  linarith

/-- A negative power is small for large arguments. -/
private theorem displacementTests_small {e c : ℝ} (he : 0 < e) (hc : 0 < c) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : ℝ, M ≤ x → x ^ (-e) ≤ c := by
  refine ⟨(max 1 (1 / c)) ^ (1 / e), Real.one_le_rpow (le_max_left _ _) (by positivity),
    fun x hx => ?_⟩
  have hx1 : 1 ≤ x := (Real.one_le_rpow (le_max_left _ _) (by positivity)).trans hx
  have hx0 : 0 < x := by linarith
  have h1 : max 1 (1 / c) ≤ x ^ e := by
    calc max 1 (1 / c) = ((max 1 (1 / c)) ^ (1 / e)) ^ e := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel he.ne', Real.rpow_one]
      _ ≤ x ^ e := Real.rpow_le_rpow (by positivity) hx he.le
  have h2 : 1 / c ≤ x ^ e := (le_max_right _ _).trans h1
  rw [Real.rpow_neg hx0.le]
  calc (x ^ e)⁻¹ ≤ (1 / c)⁻¹ := inv_anti₀ (by positivity) h2
    _ = c := by rw [one_div, inv_inv]

/-- The polynomial size of the base data at a node of a stage, with `c₀ ≤ Y ≤ 𝔪^{1/2}` and the
variance in the range `𝔪^{63}l^{−2} ≤ γ ≤ 1/𝔪`. -/
private theorem displacementTests_poly {l : ℕ} [NeZero l] (d : RespData l)
    {𝔪 γ 𝔟 Y s Ab B₀ c₀ : ℝ} (hm : d.m = 𝔪 / Y) (hβ : d.β = Y ^ 2 * remVar γ s)
    (hy : ∀ x, 3 / 4 ≤ d.y x ∧ d.y x ≤ 5 / 4) (hc₀ : 0 < c₀) (hY : c₀ ≤ Y)
    (hYm : Y ≤ 𝔪 ^ (1 / 2 : ℝ)) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) (h𝔪 : 2048 ≤ 𝔪)
    (h𝔪c : 4 / c₀ ^ 3 ≤ 𝔪) (h𝔪i : 1 / c₀ ≤ 𝔪) (hγ : 0 < γ) (hγ𝔪 : γ * 𝔪 ≤ 1)
    (h63 : 𝔪 ^ 63 ≤ γ * (l : ℝ) ^ 2) (hl : (l : ℝ) ≤ 𝔪 ^ (B₀ + 1))
    (h𝔪b : 𝔪 ≤ 𝔟 ^ Ab) (h𝔟 : 1 ≤ 𝔟) (hB₀ : 0 ≤ B₀) :
    PolySize d 𝔟 (Ab * (2 * B₀ + 64)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le hc₀ hY
  set a := Ab * (2 * B₀ + 64) with ha
  have hkey : ∀ q : ℝ, 0 ≤ q → 𝔪 ^ q ≤ 𝔟 ^ (Ab * q) := fun q hq => by
    rw [Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow h𝔪0.le h𝔪b hq
  have hU : 𝔪 ^ (64 : ℕ) ≤ 𝔟 ^ a := by
    rw [← Real.rpow_natCast]
    refine le_trans ?_ (hkey (2 * B₀ + 64) (by linarith))
    exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by push_cast; linarith)
  have hU0 : 0 < 𝔪 ^ (64 : ℕ) := by positivity
  have hUi : 𝔟 ^ (-a) ≤ (𝔪 ^ (64 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by linarith)]
    exact inv_anti₀ hU0 hU
  have hm2 : 𝔪 ^ 2 ≤ 𝔪 ^ (64 : ℕ) := pow_le_pow_right₀ h𝔪1 (by norm_num)
  have hdm : d.m = 𝔪 / Y := hm
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le h𝔪1) hγ𝔪
  -- the lower bound of the variance, from the two bounds of the side
  have hγlow : 𝔪 ^ (61 : ℕ) ≤ γ * 𝔪 ^ (2 * B₀) := by
    have hl2 : (l : ℝ) ^ 2 ≤ 𝔪 ^ (2 * B₀ + 2) := stb_l2_le h𝔪0 hl
    have e : 𝔪 ^ (2 * B₀ + 2) = 𝔪 ^ (2 * B₀) * 𝔪 ^ (2 : ℕ) := by
      rw [Real.rpow_add h𝔪0]
      norm_num
    have h1 : 𝔪 ^ (61 : ℕ) * 𝔪 ^ (2 : ℕ) ≤ γ * 𝔪 ^ (2 * B₀) * 𝔪 ^ (2 : ℕ) := by
      calc 𝔪 ^ (61 : ℕ) * 𝔪 ^ (2 : ℕ) = 𝔪 ^ 63 := by ring
        _ ≤ γ * (l : ℝ) ^ 2 := h63
        _ ≤ γ * 𝔪 ^ (2 * B₀ + 2) := mul_le_mul_of_nonneg_left hl2 hγ.le
        _ = γ * 𝔪 ^ (2 * B₀) * 𝔪 ^ (2 : ℕ) := by rw [e, mul_assoc]
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hYhalf : (𝔪 ^ (1 / 2 : ℝ)) ^ 2 = 𝔪 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
    norm_num
  have hYsq : Y ^ 2 ≤ 𝔪 := hYhalf ▸ pow_le_pow_left₀ hY0.le hYm 2
  have hYm' : Y ≤ 𝔪 := hYm.trans (by
    calc 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 := Real.rpow_one _)
  have hmass : ∀ x, d.mass x = Y ^ 3 * γ * Real.exp (-s) * d.y x ^ 2 / 𝔪 := fun x => by
    simp only [RespData.mass, RespData.h, hβ, hdm, remVar]
    field_simp
  refine ⟨?_, fun x => ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [stb_card]
    refine (stb_l2_le h𝔪0 hl).trans ((Real.rpow_le_rpow_of_exponent_le h𝔪1
      (by linarith : 2 * B₀ + 2 ≤ 2 * B₀ + 64)).trans (hkey _ (by linarith)))
  · -- the lower bound of the mass
    have hes : 1 ≤ Real.exp (-s) * 𝔪 ^ (60 : ℕ) := by
      have h1 : Real.exp s ≤ 𝔪 ^ (60 : ℕ) := by
        calc Real.exp s ≤ Real.exp (60 * Real.log 𝔪) := Real.exp_le_exp.2 hs
          _ = 𝔪 ^ (60 : ℕ) := by
              rw [show (60 : ℝ) = ((60 : ℕ) : ℝ) by norm_num, ← Real.log_pow,
                Real.exp_log (by positivity)]
      rw [Real.exp_neg, inv_mul_eq_div, one_le_div (Real.exp_pos _)]
      exact h1
    obtain ⟨hy1, -⟩ := hy x
    have hB : 0 < 𝔪 ^ (2 * B₀) := Real.rpow_pos_of_pos h𝔪0 _
    have hBU : 𝔪 ^ (2 * B₀) * 𝔪 ^ (64 : ℕ) ≤ 𝔟 ^ a := by
      have e : 𝔪 ^ (2 * B₀ + 64) = 𝔪 ^ (2 * B₀) * 𝔪 ^ (64 : ℕ) := by
        rw [Real.rpow_add h𝔪0]
        norm_num
      exact e ▸ hkey (2 * B₀ + 64) (by linarith)
    have h1 : 1 ≤ Y ^ 3 * (γ * 𝔪 ^ (2 * B₀)) * (Real.exp (-s) * 𝔪 ^ (60 : ℕ)) *
        d.y x ^ 2 := by
      have h2 : c₀ ^ 3 * 𝔪 ^ (61 : ℕ) * 1 * (3 / 4) ^ 2 ≤
          Y ^ 3 * (γ * 𝔪 ^ (2 * B₀)) * (Real.exp (-s) * 𝔪 ^ (60 : ℕ)) * d.y x ^ 2 := by
        gcongr
      have h3 : 4 ≤ c₀ ^ 3 * 𝔪 := by
        rw [div_le_iff₀ (by positivity)] at h𝔪c
        linarith
      have h4 : 4 * 1 ≤ c₀ ^ 3 * 𝔪 * 𝔪 ^ (60 : ℕ) :=
        mul_le_mul h3 (one_le_pow₀ h𝔪1) (by norm_num) (by positivity)
      have e : c₀ ^ 3 * 𝔪 ^ (61 : ℕ) * 1 * (3 / 4) ^ 2 =
          c₀ ^ 3 * 𝔪 * 𝔪 ^ (60 : ℕ) * (9 / 16) := by ring
      linarith
    rw [Real.rpow_neg (by linarith)]
    refine (inv_anti₀ (by positivity) hBU).trans ?_
    rw [hmass, inv_le_iff_one_le_mul₀ (by positivity)]
    refine (one_le_mul_of_one_le_of_one_le h1
      (one_le_pow₀ h𝔪1 : (1 : ℝ) ≤ 𝔪 ^ 3)).trans (le_of_eq ?_)
    field_simp
  · refine le_trans ?_ hU
    obtain ⟨hy1, hy2⟩ := hy x
    have hy0 : 0 ≤ d.y x := by linarith
    rw [hmass, div_le_iff₀ h𝔪0]
    have he : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hY3 : Y ^ 3 ≤ 𝔪 ^ 2 := by
      calc Y ^ 3 = Y ^ 2 * Y := by ring
        _ ≤ 𝔪 * 𝔪 := mul_le_mul hYsq hYm' hY0.le h𝔪0.le
        _ = 𝔪 ^ 2 := by ring
    calc Y ^ 3 * γ * Real.exp (-s) * d.y x ^ 2 ≤ 𝔪 ^ 2 * 1 * 1 * (5 / 4) ^ 2 := by gcongr
      _ ≤ 𝔪 ^ 2 * 𝔪 := by
          have : (25 / 16 : ℝ) ≤ 𝔪 := by linarith
          nlinarith [pow_pos h𝔪0 2]
      _ ≤ 𝔪 ^ (64 : ℕ) * 𝔪 := by gcongr
  · refine hUi.trans ?_
    rw [hdm, le_div_iff₀ hY0]
    have : (𝔪 ^ (64 : ℕ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ h𝔪1)
    calc (𝔪 ^ (64 : ℕ))⁻¹ * Y ≤ 1 * 𝔪 := mul_le_mul this hYm' hY0.le (by norm_num)
      _ = 𝔪 := one_mul _
  · refine le_trans ?_ hU
    rw [hdm, div_le_iff₀ hY0]
    have h1 : 1 ≤ 𝔪 * Y := by
      rw [div_le_iff₀ hc₀] at h𝔪i
      exact h𝔪i.trans (mul_le_mul_of_nonneg_left hY h𝔪0.le)
    calc 𝔪 ≤ 𝔪 * (𝔪 * Y) := le_mul_of_one_le_right h𝔪0.le h1
      _ = 𝔪 ^ 2 * Y := by ring
      _ ≤ 𝔪 ^ (64 : ℕ) * Y := mul_le_mul_of_nonneg_right hm2 hY0.le

/-! ### The tests and the recursion of the moments over a frame -/

set_option maxHeartbeats 1000000 in
-- one set of constants is shared by the tests and by the recursion on the good set
/-- The displacement inequalities of §18.2 [inw:12.2] on a stage, over a frame: the tests (the
maxima over the stage of the martingale primitives and of the second-order chaos of `V_j`,
`j ≤ n₀`, in every row, at the nodes where the bounds of the bundle hold) are causal, adapted and
fail with probability at most `𝔪^{−D_*}/64` given the past, and on them the integrated inequality
of the moments holds on the stage as long as the bundle held. -/
theorem displacement_tests (U : UnitFrame) (c₀ C₀ cf Cf cg Csp : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hU : U.OK c₀ C₀ cf Cf cg Csp) (t2 : Tier2) (Ab : ℝ) (hAb : 1 ≤ Ab) (t4 : Tier4) (ht4 : t4.OK)
    (Mo : ℕ) (B₀ DS aρ CF Cc : ℝ) (h5 : Step5 B₀ DS aρ CF Cc) (t6 : Tier6) (ht6 : t6.OK) (L₀ : ℝ)
    (hL₀ : t6.L₀s ≤ L₀) (t8 : Tier8) (ht8 : t8.OK 0 1 (dExp / 400)) (η : ℝ) (hη : 0 < η) :
    ∃ Ag 𝔪₀ : ℝ, 1 ≤ Ag ∧ ∀ 𝔪 γ 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    U.frame Ab B₀ L₀ Ag 𝔪 γ 𝔟 l E m g N k →
    ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    let s₀ := dExp * Real.log 𝔟
    let Λ := Real.log 𝔪
    ∃ T : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) → ℕ →
        Set (GridSpace (Site l) n Ωs),
    StepTestsE 𝔪 DS P k N (CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc) T ∧
    ∀ ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ,
    CorrHyp E 𝔪 γ 𝔟 ρ m g k N 2 Cc ℰ →
    ∀ A B : ℝ → ℝ,
      CapHyp A B (𝔪 / m.im) 𝔟 s₀ Λ ((t2.Bs + 2) * 𝔟 ^ (-(dExp / 20))) (t2.Bs + 1) 2 →
    let c : Ctx :=
      ⟨𝔪, γ, 𝔟, m.im, l, DS, firstStart g k N (30 * Λ), firstStart g k N (31 * Λ), A, B, E, m⟩
    let d₀ := clData E 𝔪 γ m.im (0, 0) (fun _ => m)
    ∀ (ω : GridSpace (Site l) n Ωs) (r e : ℕ), r < N → ω ∈ T ℰ r → k r ≤ e → e ≤ k (r + 1) →
      let D := stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r
      (∀ i, k r ≤ i → i < e → ProvBundleF t2 t4 t6 t8 c (U.delta t8 𝔟 m.im) (↑Fam) Mo d₀
        (d₀.β / d₀.m) m (D (k r)) (gridTime g (k r)) (D i) (gridTime g i)) →
      displacement_Rec 𝔟 s₀ η t4.n₀ g D (k r) e := by
  obtain ⟨hbase, hroot, -, -, hdelta, -⟩ := hU
  have hB₀ : 31 ≤ B₀ := h5.1
  have hDS : 0 < DS := h5.2.1
  have haρ : 19 ≤ aρ := h5.2.2.1
  obtain ⟨-, -, -, -, hL₀s, hτ6, hδR, hζm, hζm1, haac, -⟩ := ht6
  obtain ⟨-, -, hC8, hϑ8, -⟩ := ht8
  have hL₀0 : 0 < L₀ := hL₀s.trans_le hL₀
  have hn₀ : 1 ≤ t4.n₀ := ht4.1
  obtain ⟨n₀, hn₀e⟩ : ∃ n₀, n₀ = t4.n₀ := ⟨_, rfl⟩
  rw [← hn₀e] at hn₀ ⊢
  have hn1 : (1 : ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hAb0 : 0 < Ab := by linarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Ab * (2 * B₀ + 64) := ⟨_, rfl⟩
  have ha0 : 0 < a := by
    rw [ha]
    exact mul_pos hAb0 (by linarith)
  obtain ⟨KW, hKW⟩ : ∃ K : ℝ, K = 2 ^ 800 * (1 + ((t6.δR * t6.ζm) ^ 800)⁻¹) := ⟨_, rfl⟩
  obtain ⟨C₁, A₁, hC₁, hA₁, hstep⟩ := displacementDrift_step (4 / 3) (by norm_num) n₀
  obtain ⟨Cd, A, hCd, hA, hbr⟩ := displacementTest_branch
  choose Cj hCj hco using fun j : ℕ =>
    displacementDrift_coeff (4 / 3) a KW (j + 1) (by norm_num) ha0 (Nat.succ_pos j)
  obtain ⟨Cst, hCst⟩ : ∃ C : ℝ, C = (∑ j ∈ Finset.range n₀, Cj j) + 1 := ⟨_, rfl⟩
  have hCst0 : 0 < Cst := by
    rw [hCst]
    have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range n₀) => (hCj j).le
    linarith
  have hCjle : ∀ j < n₀, Cj j ≤ Cst := fun j hj => by
    rw [hCst]
    have := Finset.single_le_sum (fun j _ => (hCj j).le) (Finset.mem_range.2 hj)
    linarith
  obtain ⟨a₂, ha₂⟩ : ∃ e : ℕ, e = ⌈A⌉₊ + 2 := ⟨_, rfl⟩
  obtain ⟨a₁, ha₁⟩ : ∃ e : ℕ, e = ⌈A₁⌉₊ := ⟨_, rfl⟩
  obtain ⟨eK, heK⟩ : ∃ e : ℕ, e = (9 * a₂ + 1) * n₀ + 201 := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ K : ℝ, K = 8 * (8 * 4718592 * (Cd + 16) ^ 9) ^ n₀ := ⟨_, rfl⟩
  obtain ⟨eM, heM⟩ : ∃ e : ℕ, e = eK + a₁ + 202 := ⟨_, rfl⟩
  obtain ⟨Mc, hMc⟩ : ∃ M : ℝ, M = 2 * (n₀ : ℝ) + 202 + 2 * Kc + 2 * C₁ := ⟨_, rfl⟩
  have hKc0 : 0 ≤ Kc := by
    rw [hKc]
    positivity
  have hMc0 : 0 ≤ Mc := by
    have : 0 ≤ C₁ := by linarith
    rw [hMc]
    positivity
  obtain ⟨Ag, hAg⟩ : ∃ A : ℝ, A = 4 * (eM : ℝ) + 4 * aρ + DS + 2 * (eK : ℝ) + 16 := ⟨_, rfl⟩
  obtain ⟨tol, htol⟩ : ∃ t : ℝ, t = η / 4 := ⟨_, rfl⟩
  have htol0 : 0 < tol := by
    rw [htol]
    linarith
  have heM0 : (0 : ℝ) ≤ eM := Nat.cast_nonneg _
  have heK0 : (0 : ℝ) ≤ eK := Nat.cast_nonneg _
  have hAg1 : 1 ≤ Ag := by
    rw [hAg]
    linarith
  obtain ⟨m₁, hm₁⟩ := hbase Ab
  obtain ⟨m₂, hm₂⟩ := hroot Ab
  obtain ⟨m₃, hm₃⟩ := hdelta t8 hϑ8 (by linarith) (1 / 4) (by norm_num) Ab
  obtain ⟨MY, -, hMY⟩ := stb_log_large (K0 := 2 * C₀) (K1 := C₀) (K2 := 1) (e := 1 / 2)
    (by positivity) hC₀.le one_pos (by norm_num)
  obtain ⟨Mf, -, hMf⟩ := stb_log_large (K0 := Real.log (384 * n₀))
    (K1 := (2 * B₀ + 2 + DS) * Ab) (K2 := 64 * Cst ^ 2 * L₀ / tol ^ 2) (e := dExp / 25000)
    (Real.log_nonneg (by linarith)) (mul_nonneg (by linarith) hAb0.le) (by positivity)
    (by norm_num [dExp])
  obtain ⟨M48, -, hM48⟩ := stb_log_large (K0 := 1) (K1 := 1) (K2 := 1) (e := dExp / 48)
    zero_le_one zero_le_one one_pos (by norm_num [dExp])
  obtain ⟨Me, -, hMe⟩ := displacementTests_small (e := dExp / 50000)
    (c := min 1 (η / (8 * L₀)) / (2 * Cst)) (by norm_num [dExp])
    (div_pos (lt_min one_pos (by positivity)) (by positivity))
  obtain ⟨Mq, -, hMq⟩ := displacementTests_small (e := dExp / 10000) (c := 1 / 4)
    (by norm_num [dExp]) (by norm_num)
  obtain ⟨Mb, hMb⟩ : ∃ M : ℝ, M = |Mf| + |M48| + |Me| + |Mq| + 3 := ⟨_, rfl⟩
  obtain ⟨F12, hF12⟩ : ∃ t : ℝ, t = 24 * (Nat.factorial 12 * 2 ^ 12) := ⟨_, rfl⟩
  have hF120 : 0 ≤ F12 := by
    rw [hF12]
    positivity
  obtain ⟨Cm, hCm⟩ : ∃ C : ℝ, C = 4000 / 3 + 2 / c₀ + 4 / c₀ ^ 3 + 1 / c₀ +
      F12 + 2048 + (2 * C₁ + 1) + (200 * Mc + 10 ^ 4) +
      16 * L₀ / η + 1536 * n₀ * Kc ^ 2 / tol ^ 2 + |MY| := ⟨_, rfl⟩
  refine ⟨Ag, max (max (max m₁ m₂) (max m₃ Cm)) (Mb ^ Ab), hAg1,
    fun 𝔪 γ 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hfr Fam hFam => ?_⟩
  intro ρ s₀ Λ
  obtain ⟨h𝔪12, h𝔪b⟩ := max_le_iff.1 h𝔪
  obtain ⟨h𝔪a, h𝔪c⟩ := max_le_iff.1 h𝔪12
  obtain ⟨h𝔪₁, h𝔪₂⟩ := max_le_iff.1 h𝔪a
  obtain ⟨h𝔪₃, h𝔪C⟩ := max_le_iff.1 h𝔪c
  have hs1 : 0 ≤ 2 / c₀ := by positivity
  have hs2 : 0 ≤ 4 / c₀ ^ 3 := by positivity
  have hs3 : 0 ≤ 1 / c₀ := by positivity
  have hs5 : 0 ≤ 2 * C₁ + 1 := by linarith
  have hs6 : 0 ≤ 200 * Mc + 10 ^ 4 := by positivity
  have hs7 : 0 ≤ 16 * L₀ / η := by positivity
  have hs8 : 0 ≤ 1536 * n₀ * Kc ^ 2 / tol ^ 2 := by positivity
  have hs9 : 0 ≤ |MY| := abs_nonneg _
  have c4000 : 4000 / 3 ≤ 𝔪 := by linarith
  have cC : 2 / c₀ ≤ 𝔪 := by linarith
  have cc3 : 4 / c₀ ^ 3 ≤ 𝔪 := by linarith
  have cci : 1 / c₀ ≤ 𝔪 := by linarith
  have c24' : F12 ≤ 𝔪 := by linarith
  have c24 : (24 : ℝ) * (Nat.factorial 12 * 2 ^ 12) ≤ 𝔪 := hF12 ▸ c24'
  have c2048 : 2048 ≤ 𝔪 := by linarith
  have cC1 : 2 * C₁ + 1 ≤ 𝔪 := by linarith
  have cMc : 200 * Mc + 10 ^ 4 ≤ 𝔪 := by linarith
  have cL : 16 * L₀ / η ≤ 𝔪 := by linarith
  have cK : 1536 * n₀ * Kc ^ 2 / tol ^ 2 ≤ 𝔪 := by linarith
  have cMY : MY ≤ 𝔪 := by
    have := le_abs_self MY
    linarith
  obtain ⟨⟨hγ, hγ𝔪, h𝔟0, -, h𝔪𝔟, -, h63, hlB, -⟩, hmesh, hdiv⟩ :=
    hm₁ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h𝔪₁ hfr
  obtain ⟨hcY, hYC, hRe⟩ := hm₂ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h𝔪₂ hfr
  obtain ⟨-, hΔ⟩ := hm₃ B₀ L₀ Ag 𝔪 γ 𝔟 l E m n g N k h𝔪₃ hfr
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔪1 : 1 ≤ 𝔪 := by linarith
  have hMb3 : 3 ≤ Mb := by
    rw [hMb]
    linarith [abs_nonneg Mf, abs_nonneg M48, abs_nonneg Me, abs_nonneg Mq]
  have h𝔟Mb : Mb ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟0.le hAb0).1 (h𝔪b.trans h𝔪𝔟)
  have h𝔟f : Mf ≤ 𝔟 := by
    linarith [le_abs_self Mf, abs_nonneg M48, abs_nonneg Me, abs_nonneg Mq]
  have h𝔟48 : M48 ≤ 𝔟 := by
    linarith [le_abs_self M48, abs_nonneg Mf, abs_nonneg Me, abs_nonneg Mq]
  have h𝔟e : Me ≤ 𝔟 := by
    linarith [le_abs_self Me, abs_nonneg Mf, abs_nonneg M48, abs_nonneg Mq]
  have h𝔟q : Mq ≤ 𝔟 := by
    linarith [le_abs_self Mq, abs_nonneg Mf, abs_nonneg M48, abs_nonneg Me]
  have h𝔟1 : 1 < 𝔟 := by linarith
  have hY0 : 0 < m.im := lt_of_lt_of_le hc₀ hcY
  have hsq : C₀ * (2 + Real.log 𝔪) ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    have h1 := hMY 𝔪 cMY
    rw [div_one] at h1
    exact (le_of_eq (by ring)).trans h1
  have hYs : m.im ≤ 𝔪 ^ (1 / 2 : ℝ) := hYC.trans hsq
  have hY3 : m.im ^ 3 ≤ 𝔪 ^ 2 := by
    calc m.im ^ 3 ≤ (𝔪 ^ (1 / 2 : ℝ)) ^ 3 := pow_le_pow_left₀ hY0.le hYs 3
      _ = 𝔪 ^ (3 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
          norm_num
      _ ≤ 𝔪 ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
      _ = 𝔪 ^ 2 := Real.rpow_two _
  have hhh : ∀ t : ℝ, 0 ≤ t → m.im ^ 3 * (1 / 𝔪) ^ 2 * Real.exp (-t) ≤ 1 := by
    intro t ht
    have h1 : m.im ^ 3 * (1 / 𝔪) ^ 2 ≤ 1 := by
      rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact hY3
    have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc _ ≤ (1 : ℝ) * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (l : ℝ) ^ 2 := ⟨_, rfl⟩
  have h𝔪64 : 𝔪 ^ 64 ≤ (l : ℝ) ^ 2 := by
    calc 𝔪 ^ 64 = 𝔪 ^ 63 * 𝔪 := by ring
      _ ≤ γ * (l : ℝ) ^ 2 * 𝔪 := mul_le_mul_of_nonneg_right h63 h𝔪0.le
      _ = γ * 𝔪 * (l : ℝ) ^ 2 := by ring
      _ ≤ 1 * (l : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hγ𝔪 (sq_nonneg _)
      _ = (l : ℝ) ^ 2 := one_mul _
  have h𝔪V : 𝔪 ≤ V := by
    rw [hVdef]
    exact le_trans (le_self_pow₀ h𝔪1 (by norm_num)) h𝔪64
  have hV1 : 1 ≤ V := h𝔪1.trans h𝔪V
  have hV0 : 0 < V := by linarith
  have hlV : (l : ℝ) ^ 2 ≤ V := hVdef.ge
  have hVm : ‖m‖ + m.im + 2 / m.im ≤ V := by
    have h1 : ‖m‖ ≤ 𝔪 ^ (1 / 2 : ℝ) + 𝔪 ^ (1 / 2 : ℝ) := by
      refine (Complex.norm_le_abs_re_add_abs_im m).trans (add_le_add (hRe.trans hsq) ?_)
      rw [abs_of_pos hY0]
      exact hYs
    have h2 : 2 / m.im ≤ 𝔪 := le_trans (by gcongr) cC
    have h3 : 4 * 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 := by
      have e : (𝔪 ^ (1 / 2 : ℝ)) ^ 2 = 𝔪 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔪0.le]
        norm_num
      have h4 : 0 ≤ 𝔪 ^ (1 / 2 : ℝ) := Real.rpow_nonneg h𝔪0.le _
      have h5 : 4 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
        refine (pow_le_pow_iff_left₀ (by norm_num) h4 two_ne_zero).1 ?_
        rw [e]
        linarith
      calc 4 * 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 / 2 : ℝ) * 𝔪 ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h5 h4
        _ = 𝔪 := by rw [← sq, e]
    have h6 : 2 * 𝔪 ≤ V := by
      refine le_trans ?_ (hVdef ▸ h𝔪64)
      calc 2 * 𝔪 ≤ 𝔪 * 𝔪 := mul_le_mul_of_nonneg_right (by linarith) h𝔪0.le
        _ = 𝔪 ^ 2 := by ring
        _ ≤ 𝔪 ^ 64 := pow_le_pow_right₀ h𝔪1 (by norm_num)
    linarith
  have hρ : ρ = V ^ (-aρ) := by rw [hVdef]
  have hρ0 : 0 < ρ := hρ ▸ Real.rpow_pos_of_pos hV0 _
  have hρle : ρ ≤ 1 / (1000 * (4 / 3)) * V ^ (-18 : ℝ) := by
    have h1 : ρ ≤ V ^ (-19 : ℝ) := hρ ▸ Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
    have h2 : V ^ (-19 : ℝ) = V ^ (-18 : ℝ) * V⁻¹ := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hV0]
      norm_num
    have h3 : V⁻¹ ≤ 1 / (1000 * (4 / 3)) := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    rw [h2] at h1
    refine h1.trans ?_
    rw [mul_comm (1 / (1000 * (4 / 3) : ℝ))]
    exact mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hV0.le _)
  have hk : StrictMono k := hdiv.1
  obtain ⟨OK, hOKdef⟩ : ∃ OK : (ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ) →
      GridSpace (Site l) n Ωs → ℕ → Prop, OK = fun ℰ ω i =>
        displacement_Good 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m
          (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i) := ⟨_, rfl⟩
  obtain ⟨obs, hobsdef⟩ : ∃ obs : List (RespData l → RespData l → Matrix (Site l) (Site l) ℂ),
      obs = (List.range n₀).map fun jj => displacement_obsV (l := l) m.im γ 𝔟 s₀ (jj + 1) :=
    ⟨_, rfl⟩
  have hobsB : ∀ X ∈ obs, stepTestProb_ObsBorel X := fun X hX => by
    rw [hobsdef] at hX
    obtain ⟨jj, -, rfl⟩ := List.mem_map.1 hX
    exact displacementTest_measObs _ _ _ _ _
  have hmem : ∀ jj < n₀, displacement_obsV (l := l) m.im γ 𝔟 s₀ (jj + 1) ∈ obs :=
    fun jj hjj => by
      rw [hobsdef]
      exact List.mem_map.2 ⟨jj, List.mem_range.2 hjj, rfl⟩
  have hof : ∀ X ∈ obs, ∃ jj < n₀, X = displacement_obsV (l := l) m.im γ 𝔟 s₀ (jj + 1) := by
    intro X hX
    rw [hobsdef] at hX
    obtain ⟨jj, hjj, rfl⟩ := List.mem_map.1 hX
    exact ⟨jj, List.mem_range.1 hjj, rfl⟩
  have hγ1 : γ ≤ 1 := le_trans (le_mul_of_one_le_right hγ.le h𝔪1) hγ𝔪
  have h𝔪i : 0 < 1 / 𝔪 := one_div_pos.2 h𝔪0
  obtain ⟨sh, hsh⟩ : ∃ t : ℝ, t = Real.log (1 / (𝔪 * γ)) := ⟨_, rfl⟩
  have hsh0 : 0 ≤ sh := hsh ▸ (remVar_shift h𝔪0 hγ hγ𝔪 0).1
  have hshift : ∀ t : ℝ, remVar (1 / 𝔪) (t + sh) = remVar γ t := fun t => by
    rw [hsh]
    exact (remVar_shift h𝔪0 hγ hγ𝔪 t).2.symm
  have hfacts : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      let H0 := stageBase m.im (oneCell ℰ) ω (j + 1)
      let p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + sh)
      let ν₀ := (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0
      let d := stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i
      ∃ U : Set ((Site l → ℝ) × ℝ),
        (RealSym H0 ∧ IsPositiveRoot (respHam' H0 p.1) E (remVar (1 / 𝔪) p.2) ν₀ ∧
          InvBound (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) (4 / 3) ∧
          FieldCap (branchData' H0 (1 / (1 / 𝔪)) E (1 / 𝔪) (fun _ => ν₀) p) V ∧
          d = baseData H0 E 𝔪 γ m.im (gridX g γ i ω, gridTime g i) ν₀ ∧ InvBound d (4 / 3) ∧
          RootState d ∧ (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).isSome) ∧
        IsBranch' H0 E (1 / 𝔪) (fun q => (baseStep H0 E (1 / 𝔪) ρ q ν₀).getD 0) U ∧ p ∈ U ∧
        (baseStep H0 E (1 / 𝔪) ρ p ν₀).getD 0 = ν₀ ∧
        BaseExpand_Prim H0 E (1 / 𝔪) (fun q => (baseStep H0 E (1 / 𝔪) ρ q ν₀).getD 0) U V
          ((Cd + 16) * V ^ (A + 2)) ∧
        (remVar γ (gridTime g i))⁻¹ ≤ V ∧ 0 ≤ gridTime g i := by
    intro ℰ ω j i hji hij hOK hj H0 p ν₀ d
    rw [hOKdef] at hOK
    obtain ⟨hRS, hroot', hinv, hcap, hd, hinvd, hrs, hsome⟩ := displacementTests_node E 𝔪 γ 𝔟 ρ V m
      g (oneCell ℰ) k ω j i hk h𝔪0 hγ hY0 h𝔟1 hji hij hOK.1 hOK.2.1 hVm
    rw [← hsh] at hroot' hinv hcap
    obtain ⟨hst1, -⟩ := stb_stage g hdiv hj h𝔟1.le h𝔪1 hγ h63
    obtain ⟨ht0, -, hrem⟩ := hst1 i hji hij
    have hrem' : (remVar γ (gridTime g i))⁻¹ ≤ V := hrem.trans hlV
    have hrem'' : (remVar (1 / 𝔪) p.2)⁻¹ ≤ V := (congrArg Inv.inv (hshift _)).trans_le hrem'
    obtain ⟨U', hU1, hU2, hU3, hU4⟩ := hbr l H0 E (1 / 𝔪) V ρ p ν₀ hRS h𝔪i hlV (by linarith)
      hrem'' hroot' hinv hcap hρ0 hρle
    exact ⟨U', ⟨hRS, hroot', hinv, hcap, hd, hinvd, hrs, hsome⟩, hU1, hU2, hU3, hU4, hrem', ht0⟩
  have hX : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i jj : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      ∀ Z, stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
          (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i Z =
        baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
          (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
          ((stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0) (Z, gridTime g i + sh) := by
    intro ℰ ω j i jj hji hij hOK hj Z
    obtain ⟨-, ⟨-, -, -, -, hd, -⟩, -⟩ := hfacts ℰ ω j i hji hij hOK hj
    have hβ : (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).β =
        m.im ^ 2 * remVar γ (gridTime g i) := by
      rw [hd]
      rfl
    simp only [stageObsFn, displacement_obsV]
    rw [hβ, displacementTest_time hY0.ne' hγ.ne', hsh]
    exact (baseStep_shift h𝔪0 hγ (stageBase m.im (oneCell ℰ) ω (j + 1)) E m.im ρ
      (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1)) _ Z (gridTime g i)).2
  have hjet : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      ∀ jj < n₀, ∀ a b : Site l,
      let F : (Site l → ℝ) → ℂ := fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
        (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i Z a b
      ContDiffAt ℝ 2 F (gridX g γ i ω) ∧
        (∀ y, ‖fderiv ℝ F (gridX g γ i ω) (Pi.single y 1)‖ ≤ Kc * V ^ eK) ∧
        ∀ y y', ‖iteratedFDeriv ℝ 2 F (gridX g γ i ω) ![Pi.single y 1, Pi.single y' 1]‖ ≤
          Kc * V ^ eK := by
    intro ℰ ω j i hji hij hOK hj jj hjj a b F
    obtain ⟨U', -, -, hpU, -, hprim, -, ht0⟩ := hfacts ℰ ω j i hji hij hOK hj
    have hjt := displacementTest_jet (R := capLen 𝔟 s₀ (gridTime g i)) (j := jj + 1) (n₀ := n₀)
      hprim h𝔪i hY0 hlV hpU (hhh _ (add_nonneg ht0 hsh0)) (le_max_left _ _) (by omega) a b
    have e : F = fun Z => baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
        (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
        ((stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0) (Z, gridTime g i + sh) a b := by
      funext Z
      simp only [F]
      rw [hX ℰ ω j i jj hji hij hOK hj]
    rw [e]
    have hKv : 8 * (8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V) ^ n₀ * V ^ 201 ≤
        Kc * V ^ eK := by
      have h1 : V ^ (A + 2) ≤ V ^ a₂ := by
        refine (Real.rpow_le_rpow_of_exponent_le hV1 ?_).trans_eq (Real.rpow_natCast _ _)
        rw [ha₂]
        push_cast
        linarith [Nat.le_ceil A]
      have h2 : 8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V ≤
          8 * 4718592 * (Cd + 16) ^ 9 * V ^ (9 * a₂ + 1) := by
        calc 8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V
            ≤ 8 * 4718592 * ((Cd + 16) * V ^ a₂) ^ 9 * V := by gcongr
          _ = 8 * 4718592 * (Cd + 16) ^ 9 * V ^ (9 * a₂ + 1) := by
              rw [mul_pow, ← pow_mul, pow_succ, mul_comm 9 a₂]
              ring
      calc 8 * (8 * 4718592 * ((Cd + 16) * V ^ (A + 2)) ^ 9 * V) ^ n₀ * V ^ 201
          ≤ 8 * (8 * 4718592 * (Cd + 16) ^ 9 * V ^ (9 * a₂ + 1)) ^ n₀ * V ^ 201 := by
            gcongr
        _ = Kc * V ^ eK := by
            rw [hKc, heK, mul_pow, ← pow_mul, pow_add]
            ring
    exact ⟨hjt.1, fun y => (hjt.2.1 y).trans hKv, fun y y' => (hjt.2.2 y y').trans hKv⟩
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = 2 * Cst * 𝔟 ^ (-(dExp / 50000)) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ t : ℝ, t = 4 * Cst ^ 2 * 𝔟 ^ (-(dExp / 25000)) := ⟨_, rfl⟩
  have h𝔟p : 0 < 𝔟 := h𝔟0
  have hθ0 : 0 < θ := by
    rw [hθ]
    have := Real.rpow_pos_of_pos h𝔟p (-(dExp / 25000))
    positivity
  have hε0 : 0 ≤ ε := by
    rw [hε]
    have := Real.rpow_pos_of_pos h𝔟p (-(dExp / 50000))
    positivity
  have hε1 : ε ≤ min 1 (η / (8 * L₀)) := by
    have h := hMe 𝔟 h𝔟e
    rw [le_div_iff₀ (by positivity)] at h
    rw [hε]
    linarith
  have hcoef : ∀ (ℰ : ℕ → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℝ)
      (ω : GridSpace (Site l) n Ωs) (j i : ℕ), k j ≤ i → i < k (j + 1) → OK ℰ ω i → j < N →
      ∀ jj < n₀, ∀ x : Site l,
      let F := baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
        (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
        ((stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0)
      let p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + sh)
      let d := stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i
      ‖genM (1 / 𝔪) F p x x -
          ((-(((jj + 1 : ℕ) : ℝ) + 200) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) d x +
            ((jj + 1 : ℕ) : ℝ) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) d x : ℝ) : ℂ)‖ ≤
          ε ∧
        ∑ y, ‖noiseM (1 / 𝔪) F p y x x‖ ^ 2 ≤ θ := by
    intro ℰ ω j i hji hij hOK hj jj hjj x F p d
    obtain ⟨U', ⟨hRS, -, -, -, hd, hinvd, hrs, -⟩, hbranch, hpU, hνp, -, -, ht0⟩ :=
      hfacts ℰ ω j i hji hij hOK hj
    rw [hOKdef] at hOK
    obtain ⟨hfield, -, hJ, hKWd, hCline⟩ := hOK
    have hdlib : d = Anderson2D.Stage.baseData (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪)
        m.im p ((stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0) := by
      refine hd.trans ?_
      simp only [p, hsh]
      exact baseData_shift h𝔪0 hγ _ E m.im _ _ _
    have eD : Anderson2D.Stage.baseBranch (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im
        (fun q => (baseStep (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) ρ q
          ((stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0)).getD 0) p = d := by
      unfold Anderson2D.Stage.baseBranch
      exact (congrArg (Anderson2D.Stage.baseData (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪)
        m.im p) hνp).trans hdlib.symm
    have hsize : PolySize d 𝔟 a := by
      rw [ha]
      obtain ⟨hst1, -⟩ := stb_stage g hdiv hj h𝔟1.le h𝔪1 hγ h63
      refine displacementTests_poly d (Y := m.im) (s := gridTime g i) (c₀ := c₀) (𝔪 := 𝔪) (γ := γ)
        ?_ ?_ ?_ hc₀ hcY hYs ht0 (hst1 i hji hij).2.1 c2048 cc3 cci hγ hγ𝔪 h63 hlB h𝔪𝔟 h𝔟1.le
        (by linarith)
      · simp only [d]
        rw [hd]
        rfl
      · simp only [d]
        rw [hd]
        rfl
      · intro y
        have h2 : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY0.ne']
        have h3 := Complex.abs_im_le_norm (d.ν y - m / (m.im : ℂ))
        rw [Complex.sub_im, h2] at h3
        have h1 := abs_le.1 (h3.trans (hfield y))
        change 3 / 4 ≤ (d.ν y).im ∧ (d.ν y).im ≤ 5 / 4
        constructor <;> linarith [h1.1, h1.2]
    have hst : BranchState' (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im a (4 / 3) 𝔟
        (fun q => (baseStep (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) ρ q
          ((stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0)).getD 0) U' p := by
      refine ⟨hRS, h𝔪i, hY0, h𝔟1, hbranch, hpU, ?_, ?_⟩
      · rw [eD]
        exact hinvd
      · rw [eD]
        exact hsize
    have hm0 : 0 < d.m := hrs.2.1
    have hJm : d.J 0 ≤ d.m := hJ.trans (mul_le_of_le_one_right hm0.le
      (Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp])))
    have hR : 0 < capLen 𝔟 s₀ (gridTime g i) := lt_of_lt_of_le one_pos (le_max_left _ _)
    have h := hco jj l (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im 𝔟
      (capLen 𝔟 s₀ (gridTime g i)) (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000))) _ U' p hR hst
      (by rw [eD]; exact hJm) (by rw [eD]; exact hKWd) (by rw [eD]; exact hCline) x
    rw [eD] at h
    obtain ⟨h1, h2⟩ := h
    have hJ0 : 0 ≤ d.J 0 := by
      refine Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg ?_ ?_) (sq_nonneg _)
      · exact mul_nonneg (div_nonneg hrs.1.le hm0.le) (sq_nonneg _)
      · simp
    have hq : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 24)) := by
      have h3 : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
        rw [div_le_iff₀ hm0, mul_comm]
        exact hJ
      refine (Real.sqrt_le_sqrt h3).trans_eq ?_
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h𝔟p.le]
      ring_nf
    have hq' : Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 50000)) :=
      hq.trans (Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp]))
    have he : d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) * d.J 0 ^ (1 / 4 : ℝ) /
        Real.sqrt d.m ≤ 𝔟 ^ (-(dExp / 50000)) := by
      have h3 : d.J 0 ^ (1 / 4 : ℝ) ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 48)) := by
        refine (Real.rpow_le_rpow hJ0 hJ (by norm_num)).trans_eq ?_
        rw [Real.mul_rpow hm0.le (Real.rpow_nonneg h𝔟p.le _), ← Real.rpow_mul h𝔟p.le]
        ring_nf
      have h4 : d.m ^ (1 / 4 : ℝ) * d.m ^ (1 / 4 : ℝ) = Real.sqrt d.m := by
        rw [← Real.rpow_add hm0, Real.sqrt_eq_rpow]
        norm_num
      have h5 : 𝔟 ^ (-(dExp / 48)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp])
      have h6 : 0 ≤ 𝔟 ^ (-(dExp / 50000)) := Real.rpow_nonneg h𝔟p.le _
      have h7 : 0 ≤ d.m ^ (1 / 4 : ℝ) := Real.rpow_nonneg hm0.le _
      rw [div_le_iff₀ (Real.sqrt_pos.2 hm0)]
      calc _ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) *
            (d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 48))) :=
            mul_le_mul_of_nonneg_left h3 (mul_nonneg h7 h6)
        _ = 𝔟 ^ (-(dExp / 50000)) * 𝔟 ^ (-(dExp / 48)) *
            (d.m ^ (1 / 4 : ℝ) * d.m ^ (1 / 4 : ℝ)) := by ring
        _ ≤ 𝔟 ^ (-(dExp / 50000)) * 1 * Real.sqrt d.m := by
            rw [h4]
            gcongr
        _ = _ := by ring
    have hlog : (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) ≤ 𝔟 ^ (-(dExp / 50000)) := by
      have h3 := hM48 𝔟 h𝔟48
      rw [div_one, one_mul] at h3
      calc _ ≤ 𝔟 ^ (dExp / 48) * 𝔟 ^ (-(dExp / 24)) :=
            mul_le_mul h3 hq (Real.sqrt_nonneg _) (Real.rpow_nonneg h𝔟p.le _)
        _ = 𝔟 ^ (-(dExp / 48)) := by
            rw [← Real.rpow_add h𝔟p]
            ring_nf
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [dExp])
    have he0 : 0 ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) * d.J 0 ^ (1 / 4 : ℝ) /
        Real.sqrt d.m := by
      have := Real.rpow_nonneg hm0.le (1 / 4 : ℝ)
      have := Real.rpow_nonneg h𝔟p.le (-(dExp / 50000))
      have := Real.rpow_nonneg hJ0 (1 / 4 : ℝ)
      positivity
    have hlog0 : 0 ≤ (1 + Real.log 𝔟) * Real.sqrt (d.J 0 / d.m) :=
      mul_nonneg (add_nonneg zero_le_one (Real.log_nonneg h𝔟1.le)) (Real.sqrt_nonneg _)
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · refine (mul_le_mul (hCjle jj hjj) (add_le_add hlog he) (add_nonneg hlog0 he0)
        hCst0.le).trans_eq ?_
      rw [hε]
      ring
    · have h3 := mul_le_mul (hCjle jj hjj) (add_le_add hq' he)
        (add_nonneg (Real.sqrt_nonneg _) he0) hCst0.le
      refine (pow_le_pow_left₀ (mul_nonneg (hCj jj).le
        (add_nonneg (Real.sqrt_nonneg _) he0)) h3 2).trans_eq ?_
      have e : (𝔟 ^ (-(dExp / 50000))) ^ 2 = 𝔟 ^ (-(dExp / 25000)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟p.le]
        ring_nf
      rw [hθ, ← e]
      ring
  refine ⟨fun ℰ r => {ω | StageTestOK E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k (OK ℰ) obs obs tol tol ω r},
    ⟨?_, fun ℰ hℰ => ?_⟩, ?_⟩
  · intro ℰ ℰ' j ω h
    have hag : ∀ j' ≤ j, (oneCell ℰ).V j' ω = (oneCell ℰ').V j' ω ∧
        (oneCell ℰ).Φ j' ω = (oneCell ℰ').Φ j' ω := fun j' hj' => ⟨rfl, funext fun _ => h j' hj'⟩
    refine stepTestProb_stageTestOK_congr E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') k hk (OK ℰ)
      (OK ℰ') obs obs tol tol ω j (fun r hr => ?_) (fun i hi hi' X =>
        (stepTestProb_local_causal E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k hk ω j hag i hi
          hi').2 X)
    have h2 := ((stepTestProb_node_causal E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) (oneCell ℰ') rfl k hk ω j
      hag).2 (k j + r) (Nat.le_add_right _ _) (by omega)).2
    simp only [hOKdef, h2]
  · have hsym := hℰ.1.1
    have hΦ : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).Φ j ω i := fun j _ =>
      hℰ.1.2 j
    have hV' : ∀ j i, Measurable[gridPast (k j)] fun ω => (oneCell ℰ).V j ω i := fun _ _ =>
      measurable_const
    have hOKm : ∀ i, MeasurableSet[gridPast i] {ω | OK ℰ ω i} := by
      intro i
      obtain ⟨-, hG, hν⟩ := stageData_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk.monotone hΦ hV' i
      have e : ∀ ω, stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i =
          ⟨𝔪 / m.im, m.im ^ 2 * remVar γ (gridTime g i),
            (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).G,
            (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).ν⟩ := fun ω => by
        unfold stageData
        split_ifs <;> rfl
      have h := displacementTest_measGood (mα := gridPast i) 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m
        (𝔪 / m.im) (m.im ^ 2 * remVar γ (gridTime g i))
        (fun a b => stp_meas_matrix.1 hG a b) (fun a => (measurable_pi_apply a).comp hν)
      have eset : {ω | OK ℰ ω i} = {ω | displacement_Good 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m
          ⟨𝔪 / m.im, m.im ^ 2 * remVar γ (gridTime g i),
            (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).G,
            (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).ν⟩} := by
        ext ω
        rw [hOKdef]
        exact iff_of_eq (congrArg (displacement_Good 𝔟 (capLen 𝔟 s₀ (gridTime g i)) KW m)
          (e ω))
      rw [eset]
      exact h
    have hbefore : ∀ j ω i, k j ≤ i → i < k j + stageStop (OK ℰ ω) k j →
        OK ℰ ω i ∧ i < k (j + 1) := by
      intro j ω i h1 h2
      have h3 := stepTestProb_stop_le (OK ℰ ω) k j
      have h4 := hk (Nat.lt_add_one j)
      have h5 := stepTestProb_stop_ok (OK ℰ ω) k j (r := i - k j) (by omega)
      rw [Nat.add_sub_cancel' h1] at h5
      exact ⟨h5, by omega⟩
    have hjet' : ∀ j < N, ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ℰ ω) k j →
        ∀ a b : Site l,
        let F : (Site l → ℝ) → ℂ := fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i Z a b
        ContDiffAt ℝ 2 F (gridX g γ i ω) ∧
          (∀ y, ‖fderiv ℝ F (gridX g γ i ω) (Pi.single y 1)‖ ≤ Kc * V ^ eK) ∧
          ∀ y y', ‖iteratedFDeriv ℝ 2 F (gridX g γ i ω)
            ![Pi.single y 1, Pi.single y' 1]‖ ≤ Kc * V ^ eK := by
      intro j hj X hXm ω i h1 h2 a b
      obtain ⟨jj, hjj, rfl⟩ := hof X hXm
      obtain ⟨hO, h3⟩ := hbefore j ω i h1 h2
      exact hjet ℰ ω j i h1 h3 hO hj jj hjj a b
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · exact stepTestProb_stageTestOK_measurable E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY0.ne'
        (OK ℰ) obs obs tol tol j (fun i hi => gridPast_mono hi.le _ (hOKm i)) hobsB hobsB
        (fun X hXm ω i h1 h2 a b =>
          (hjet' j hj X hXm ω i h1 h2 a b).1.differentiableAt (by norm_num))
        (fun X hXm ω i h1 h2 a b => (hjet' j hj X hXm ω i h1 h2 a b).1)
    · obtain ⟨-, hdur⟩ := stb_stage g hdiv hj h𝔟1.le h𝔪1 hγ h63
      have hbrk : ∀ X ∈ obs, ∀ ω i, k j ≤ i → i < k j + stageStop (OK ℰ ω) k j →
          ∀ w : Site l → ℂ,
          g.stepVarN γ i * ∑ y, ∑ p,
              ‖(stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y *ᵥ w) p‖ ^ 2 ≤
            θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 ∧
          g.stepVarN γ i * ∑ y, ∑ p,
              ‖((stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j X i y)ᴴ *ᵥ w) p‖ ^ 2 ≤
            θ * (gridTime g (i + 1) - gridTime g i) * ∑ p, ‖w p‖ ^ 2 := by
        intro X hXm ω i h1 h2 w
        obtain ⟨jj, hjj, rfl⟩ := hof X hXm
        obtain ⟨hO, h3⟩ := hbefore j ω i h1 h2
        obtain ⟨D, hDdef⟩ : ∃ D : Site l → Site l → ℂ, D = fun y a => fderiv ℝ (fun Z =>
            stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
              (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i Z a a)
            (gridX g γ i ω) (Pi.single y 1) := ⟨_, rfl⟩
        have hD : ∀ y, stepTestBound_D E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
            (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i y = diagonal (D y) := by
          intro y
          ext a b
          by_cases hab : a = b
          · subst hab
            rw [diagonal_apply_eq, hDdef]
            rfl
          · rw [diagonal_apply_ne _ hab]
            have e : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
                (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i Z a b) = fun _ => 0 := by
              funext Z
              rw [hX ℰ ω j i jj h1 h3 hO hj]
              simp only [baseObsFn, displacementDrift_obs, diagonal_apply_ne _ hab]
            change fderiv ℝ (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
                (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i Z a b)
              (gridX g γ i ω) (Pi.single y 1) = 0
            rw [e]
            simp
        have hvb := (stb_stepVar g hγ.le i).2
        have hΔs : 0 ≤ gridTime g (i + 1) - gridTime g i :=
          sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
        have hnoise : ∀ a, remVar γ (gridTime g i) * ∑ y, ‖D y a‖ ^ 2 ≤ θ := by
          intro a
          refine le_trans (le_of_eq ?_) (hcoef ℰ ω j i h1 h3 hO hj jj hjj a).2
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have e : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω j
              (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i Z a a) = fun Z =>
              baseObsFn (stageBase m.im (oneCell ℰ) ω (j + 1)) E (1 / 𝔪) m.im ρ
                (displacementDrift_obs (capLen 𝔟 s₀ (gridTime g i)) (jj + 1))
                ((stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0) (Z, gridTime g i + sh)
                a a := by
            funext Z
            rw [hX ℰ ω j i jj h1 h3 hO hj]
          have hβ : 0 ≤ remVar γ (gridTime g i) := mul_nonneg hγ.le (Real.exp_pos _).le
          rw [hDdef]
          simp only [e, noiseM, noiseCoef, of_apply, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, hshift, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
            Real.sq_sqrt hβ]
        simp only [hD]
        refine ⟨stb_diagBracket D hvb hΔs hnoise w, ?_⟩
        simp only [diagonal_conjTranspose]
        refine stb_diagBracket (fun y => star (D y)) hvb hΔs (fun a => ?_) w
        simpa only [Pi.star_apply, norm_star] using hnoise a
      have hfail := stb_stageFail P E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hΦ hV' hY0.ne' hγ h𝔪0 (OK ℰ)
        hOKm
        obs obs hobsB hobsB (tol := tol) (tolχ := tol) (θ := θ) (T := 2 * L₀) (K := Kc * V ^ eK)
        (M := γ * g.mesh) j htol0 htol0 hθ0 (by linarith) hdur
        (fun i => stb_stepVar_mesh g hγ.le i)
        (fun X hXm ω i h1 h2 a b =>
          (hjet' j hj X hXm ω i h1 h2 a b).1.differentiableAt (by norm_num))
        (fun X hXm ω i h1 h2 a b => (hjet' j hj X hXm ω i h1 h2 a b).1) hbrk
        (fun X hXm ω i h1 h2 a a' y y' => (hjet' j hj X hXm ω i h1 h2 a a').2.2 y y')
      have hlen : obs.length = n₀ := by rw [hobsdef, List.length_map, List.length_range]
      rw [hlen] at hfail
      have hmesh' : g.mesh ≤ V ^ (-Ag) := by
        rw [hVdef]
        exact hmesh
      have hm0 : 0 ≤ g.mesh := by
        have h := (stb_stepVar g zero_le_one 0).1.trans (stb_stepVar_mesh g zero_le_one 0)
        rwa [one_mul] at h
      have t1 : 2 * (Fintype.card (Site l) : ℝ) * ∑ i ∈ Finset.Ico (k j) (min (k (j + 1)) n),
          Real.exp (-(g.stepVarN γ i ^ (-(1 / 6 : ℝ))) / 2) ≤ 𝔪 ^ (-DS) / 192 := by
        refine (stb_rate_draw g (𝔪 := 𝔪) (γ := γ) (DS := DS + 1) (Ag := Ag) hγ hγ𝔪 h𝔪1
          (c24.trans (le_self_pow₀ h𝔪1 two_ne_zero)) (hVdef ▸ h𝔪V) hmesh
          (by rw [hAg]; linarith) (by linarith) (k j) (k (j + 1))).trans ?_
        have e : 𝔪 ^ (-(DS + 1)) = 𝔪 ^ (-DS) / 𝔪 := by
          rw [neg_add, Real.rpow_add h𝔪0, Real.rpow_neg_one, div_eq_mul_inv]
        rw [e, div_div]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg h𝔪0.le _) (by norm_num) (by linarith)
      have t2' : (n₀ : ℝ) * (2 * (Fintype.card (Site l) : ℝ) *
          Real.exp (-tol ^ 2 / (8 * (θ * (2 * L₀))))) ≤ 𝔪 ^ (-DS) / 192 := by
        have hlog := hMf 𝔟 h𝔟f
        have hexp : Real.exp (-tol ^ 2 / (8 * (θ * (2 * L₀)))) ≤
            (384 * (n₀ : ℝ))⁻¹ * 𝔪 ^ (-(2 * B₀ + 2 + DS)) := by
          have e1 : -tol ^ 2 / (8 * (θ * (2 * L₀))) =
              -(𝔟 ^ (dExp / 25000) / (64 * Cst ^ 2 * L₀ / tol ^ 2)) := by
            have h1 := (Real.rpow_pos_of_pos h𝔟p (dExp / 25000)).ne'
            have h2 := hCst0.ne'
            have h3 := hL₀0.ne'
            have h4 := htol0.ne'
            rw [hθ, Real.rpow_neg h𝔟p.le]
            field_simp
            ring
          rw [e1]
          refine (Real.exp_le_exp.2 (neg_le_neg hlog)).trans ?_
          rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e2 : Real.exp (-((2 * B₀ + 2 + DS) * Ab * Real.log 𝔟)) =
              (𝔟 ^ Ab) ^ (-(2 * B₀ + 2 + DS)) := by
            rw [← Real.rpow_mul h𝔟p.le, Real.rpow_def_of_pos h𝔟p]
            ring_nf
          rw [e2]
          exact Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪𝔟 (by linarith)
        have hl2 := stb_l2_le h𝔪0 hlB
        rw [stb_card]
        calc (n₀ : ℝ) * (2 * (l : ℝ) ^ 2 * Real.exp (-tol ^ 2 / (8 * (θ * (2 * L₀)))))
            ≤ (n₀ : ℝ) * (2 * 𝔪 ^ (2 * B₀ + 2) *
                ((384 * (n₀ : ℝ))⁻¹ * 𝔪 ^ (-(2 * B₀ + 2 + DS)))) := by
              have := Real.rpow_nonneg h𝔪0.le (2 * B₀ + 2)
              gcongr
          _ = 𝔪 ^ (-DS) / 192 := by
              have e3 : 𝔪 ^ (2 * B₀ + 2) * 𝔪 ^ (-(2 * B₀ + 2 + DS)) = 𝔪 ^ (-DS) := by
                rw [← Real.rpow_add h𝔪0]
                ring_nf
              have h1 : (n₀ : ℝ) ≠ 0 := by linarith
              rw [← e3]
              field_simp
              ring
      have t3 : (n₀ : ℝ) * ((Fintype.card (Site l) : ℝ) ^ 2 *
          (8 * ((γ * g.mesh) * γ * (Fintype.card (Site l) : ℝ) ^ 2 *
            (Kc * V ^ eK) ^ 2) / tol ^ 2)) ≤ 𝔪 ^ (-DS) / 192 := by
        rw [stb_card, ← hVdef]
        have h1 : 8 * n₀ * Kc ^ 2 / tol ^ 2 ≤ V / 192 := by
          have e : 8 * n₀ * Kc ^ 2 / tol ^ 2 = 1536 * n₀ * Kc ^ 2 / tol ^ 2 / 192 := by ring
          rw [e]
          exact div_le_div_of_nonneg_right (cK.trans h𝔪V) (by norm_num)
        have h2 : g.mesh * γ ^ 2 ≤ V ^ (-Ag) := by
          have h3 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ.le hγ1
          exact (mul_le_of_le_one_right hm0 h3).trans hmesh'
        calc (n₀ : ℝ) * (V ^ 2 * (8 * ((γ * g.mesh) * γ * V ^ 2 * (Kc * V ^ eK) ^ 2) /
              tol ^ 2)) = (8 * n₀ * Kc ^ 2 / tol ^ 2) * V ^ (4 + 2 * eK) *
              (g.mesh * γ ^ 2) := by
              rw [pow_add, mul_comm 2 eK, pow_mul]
              ring
          _ ≤ V / 192 * V ^ (4 + 2 * eK) * V ^ (-Ag) := by
              have : 0 ≤ g.mesh * γ ^ 2 := mul_nonneg hm0 (sq_nonneg _)
              gcongr
          _ = V ^ (((5 + 2 * eK : ℕ) : ℝ) + -Ag) / 192 := by
              rw [Real.rpow_add hV0, Real.rpow_natCast,
                show 5 + 2 * eK = (4 + 2 * eK) + 1 by ring, pow_succ]
              ring
          _ ≤ 𝔪 ^ (-DS) / 192 := by
              refine div_le_div_of_nonneg_right ?_ (by norm_num)
              refine (Real.rpow_le_rpow_of_exponent_le hV1 ?_).trans
                (Real.rpow_le_rpow_of_nonpos h𝔪0 h𝔪V (by linarith))
              rw [hAg]
              push_cast
              linarith
      intro Ev hEv
      refine (hfail Ev hEv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
      have : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
      linarith
  · intro ℰ hℰ A' B' _ c d₀ ω r e hr hω _ hek D hProv
    have hsym := hℰ.1.1
    have hcorr : stageCorrE (oneCell ℰ) = ℰ :=
      funext fun j' => funext fun ω' => stageCorrE_oneCell ℰ hsym j' ω'
    have hOKP : ∀ i, k r ≤ i → i < e → OK ℰ ω i ∧
        D i = stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i := by
      intro i h1 h2
      have h3 : i < k (r + 1) := lt_of_lt_of_le h2 hek
      have hD : D i = stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i := by
        change stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = _
        rw [stageRunDataE_eq_data E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i h1 h3,
          stageDataE_oneCell E 𝔪 γ 𝔟 ρ m g ℰ k hsym ω i]
      refine ⟨?_, hD⟩
      obtain ⟨hOrd, -, -, -, -, -, hRow, hAct, -⟩ := hProv i h1 h2
      rw [hD] at hOrd hRow hAct
      obtain ⟨hf, -, -, hQ, -, hJ, hB, -⟩ := hOrd
      have hfield : ∀ x, ‖(stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).ν x -
          m / (m.im : ℂ)‖ ≤ 1 / 4 := fun x => (hf x).trans hΔ
      have hsome : (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).isSome := by
        refine displacement_isSome (m := m) hY0 (Δ := 1 / 4) (by norm_num) fun x => ?_
        have h := hfield x
        have e' : (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).ν x =
            (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0 x / (m.im : ℂ) := by
          have h0 : ¬ i < k 0 := not_lt.2 ((hk.monotone (Nat.zero_le r)).trans h1)
          unfold stageData
          rw [ite_eq_right h0]
          rfl
        rwa [e'] at h
      have hrs : RootState (stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i) :=
        (stage_rootState E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k hk hγ h𝔪0 hY0 h𝔟1 ω).2 i
          ((hk.monotone (Nat.zero_le r)).trans h1) hsome
      have hR : 0 < capLen 𝔟 s₀ (gridTime g i) := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hζ : t6.ζm ≤ zetaRamp t6.ζm (gridTime g (k r)) (gridTime g i) := by
        refine le_min hζm1 (le_mul_of_one_le_right hζm.le (Real.one_le_exp ?_))
        have := stb_time_mono g h1
        linarith
      rw [hOKdef]
      set d := stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i with hd
      refine ⟨hfield, ?_, hJ.trans hB, fun x => ?_, fun v => ?_⟩
      · intro v
        exact (hQ v).trans (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.rpow_nonneg h𝔟p.le _) (hMq 𝔟 h𝔟q) 2)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      · rw [hKW]
        exact displacement_moment hrs hR (mul_pos hδR hζm)
          (mul_le_mul_of_nonneg_left hζ hδR.le) hτ6.le hRow x
      · obtain ⟨F, hF⟩ : (Fam : Set (Site l → ℝ)).Nonempty := ⟨_, hFam.2.1 ⟨0, rfl⟩⟩
        obtain ⟨-, -, t₁, t₂, ht, h1', h2'⟩ := hAct 0 le_rfl haac.le F hF 1 (Or.inl rfl)
        have h0 : ∀ (ζ R σ : ℝ), conjW d 0 ζ t6.bS R σ F = 1 := fun ζ R σ => by
          simp [conjW, expWeight]
        simp only [h0, one_mul, mul_one] at h1' h2'
        have hmass : ∀ a, 0 < d.mass a := (field_markov d hrs).2.2.2.2.1
        have ht2 : 0 ≤ t₂ := by
          have h4 : 0 < Real.sqrt (d.m * d.mass 0) :=
            Real.sqrt_pos.2 (mul_pos hrs.2.1 (hmass 0))
          have h5 : 0 ≤ wNorm 4 d.mass (fun z => d.C z 0) :=
            Real.rpow_nonneg (Finset.sum_nonneg fun a _ => mul_nonneg
              (Real.rpow_nonneg (hmass a).le _) (Real.rpow_nonneg (norm_nonneg _) _)) _
          exact nonneg_of_mul_nonneg_left (h5.trans (h2' 0)) h4
        refine (h1' v).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
        have : t₁ ≤ d.m ^ (1 / 4 : ℝ) * 𝔟 ^ (-(dExp / 50000)) := by linarith
        exact this
    have hstop : e - k r ≤ stageStop (OK ℰ ω) k r := by
      by_contra hlt
      rw [not_le] at hlt
      have h1 := stepTestProb_stop_fail (OK ℰ ω) k r (by omega)
      exact h1 (hOKP _ (Nat.le_add_right _ _) (by omega)).1
    obtain ⟨hdraw, hprim, hchaos⟩ := hω
    have hkn : k (r + 1) ≤ n := (hk.monotone (Nat.succ_le_of_lt hr)).trans hdiv.2.1
    obtain ⟨F, hFdef⟩ : ∃ F : ℕ → ℕ → (Site l → ℝ) → Matrix (Site l) (Site l) ℂ,
        F = fun jj => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r
          (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) := ⟨_, rfl⟩
    obtain ⟨lin, hlin⟩ : ∃ lin : ℕ → ℕ → Site l → ℂ, lin = fun i jj x =>
        ((Real.sqrt (g.stepVarN γ i) : ℝ) : ℂ) * ∑ y, ((drawAt ω i y : ℝ) : ℂ) *
          fderiv ℝ (fun Z => F jj i Z x x) (gridX g γ i ω) (Pi.single y 1) := ⟨_, rfl⟩
    obtain ⟨chs, hchs⟩ : ∃ chs : ℕ → ℕ → Site l → ℂ, chs = fun i jj x =>
        ((g.stepVarN γ i / 2 : ℝ) : ℂ) *
          ((fun y => ((drawAt ω i y : ℝ) : ℂ)) ⬝ᵥ (stageHess (F jj i) (gridX g γ i ω) x x *ᵥ
              fun y => ((drawAt ω i y : ℝ) : ℂ)) -
            (stageHess (F jj i) (gridX g γ i ω) x x).trace) := ⟨_, rfl⟩
    have hnodes : ∀ i, k r ≤ i → i < e → ∀ jj < n₀, ∀ x : Site l,
        displacementDrift_V (capLen 𝔟 s₀ (gridTime g (i + 1))) (jj + 1) (D (i + 1)) x ≤
          displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
            (gridTime g (i + 1) - gridTime g i) *
              (-(((jj + 1 : ℕ) : ℝ) + 100) *
                  displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
                ((jj + 1 : ℕ) : ℝ) *
                  displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) (D i) x) +
            (lin i jj x).re + (chs i jj x).re +
            (gridTime g (i + 1) - gridTime g i) * (ε + 2 / V) := by
      intro i h1 h2 jj hjj x
      have h3 : i < k (r + 1) := lt_of_lt_of_le h2 hek
      have hin : i < n := lt_of_lt_of_le h3 hkn
      obtain ⟨hOi, hDi⟩ := hOKP i h1 h2
      obtain ⟨U', ⟨hRS, hroot', hinv, hcap, hd, -, hrs, hsome⟩, -, -, hνp, -, hrem, ht0⟩ :=
        hfacts ℰ ω r i h1 h3 hOi hr
      have hco' := (hcoef ℰ ω r i h1 h3 hOi hr jj hjj x).1
      have hje := hjet ℰ ω r i h1 h3 hOi hr jj hjj x x
      have hXe := hX ℰ ω r i jj h1 h3 hOi hr
      rw [hDi]
      set H0 := stageBase m.im (oneCell ℰ) ω (r + 1) with hH0
      set ν₀ := (stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i).getD 0 with hν₀
      set d := stageData E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i with hdd
      set p : (Site l → ℝ) × ℝ := (gridX g γ i ω, gridTime g i + sh) with hp
      set p' : (Site l → ℝ) × ℝ := (gridX g γ (i + 1) ω, gridTime g (i + 1) + sh) with hp'
      set R := capLen 𝔟 s₀ (gridTime g i) with hRdef
      set R' := capLen 𝔟 s₀ (gridTime g (i + 1)) with hR'def
      set Fb := baseObsFn H0 E (1 / 𝔪) m.im ρ (displacementDrift_obs R (jj + 1)) ν₀ with hFb
      have hD1 : D (i + 1) = baseData H0 E 𝔪 γ m.im (gridX g γ (i + 1) ω, gridTime g (i + 1))
          ((baseStep H0 E γ ρ (gridX g γ (i + 1) ω, gridTime g (i + 1)) ν₀).getD 0) := by
        have hH : stageBaseE m.im ℰ ω (r + 1) = H0 := by
          change stageBaseE m.im ℰ ω (r + 1) =
            stageBaseE m.im (stageCorrE (oneCell ℰ)) ω (r + 1)
          rw [hcorr]
        have hrun : stageRunE E 𝔪 γ 𝔟 ρ m g ℰ k ω r i = some ν₀ := by
          rw [stageRunE_eq_root E 𝔪 γ 𝔟 ρ m g ℰ k hk ω r i h1 h3]
          have e' : stageRootE E 𝔪 γ 𝔟 ρ m g ℰ k ω i =
              stageRoot E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω i := by
            rw [stageRoot_eq_E, hcorr]
          rw [e']
          obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hsome
          rw [hν₀, hν]
          rfl
        change stageRunDataE E 𝔪 γ 𝔟 ρ m g ℰ k ω r (i + 1) = _
        unfold stageRunDataE
        rw [stageRunE_succ E 𝔪 γ 𝔟 ρ m g ℰ k ω r i h1, hrun, hH]
        rfl
      have hD1lib : D (i + 1) = Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p'
          ((baseStep H0 E (1 / 𝔪) ρ p' ν₀).getD 0) := by
        refine hD1.trans ?_
        simp only [hp', hsh]
        rw [(baseStep_shift h𝔪0 hγ H0 E m.im ρ (fun _ => 0) ν₀ (gridX g γ (i + 1) ω)
          (gridTime g (i + 1))).1]
        exact baseData_shift h𝔪0 hγ _ E m.im _ _ _
      have hdlib : d = Anderson2D.Stage.baseData H0 E (1 / 𝔪) m.im p ν₀ := by
        refine hd.trans ?_
        simp only [hp, hsh]
        exact baseData_shift h𝔪0 hγ _ E m.im _ _ _
      obtain ⟨τ, hτ⟩ : ∃ t : ℝ, t = gridTime g (i + 1) - gridTime g i := ⟨_, rfl⟩
      rw [← hτ]
      have hτ0 : 0 ≤ τ := hτ ▸ sub_nonneg.2 (stb_time_mono g (Nat.le_succ i))
      obtain ⟨v, hv⟩ : ∃ v : ℝ, v = g.stepVarN γ i := ⟨_, rfl⟩
      have hv0 : 0 ≤ v := hv ▸ (stb_stepVar g hγ.le i).1
      have hτmesh : τ ≤ V ^ (-Ag) := by
        refine hτ ▸ (stb_step_le_mesh g i).trans ?_
        rw [hVdef]
        exact hmesh
      have hτV : τ ≤ V⁻¹ := by
        refine hτmesh.trans ?_
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le hV1 (by linarith)
      have hτ100 : 100 * τ ≤ 1 := by
        have h4 : V⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
        linarith
      have hτ1 : τ ≤ 1 := by linarith
      have hvτ : v ≤ τ := by
        rw [hv, hτ]
        refine (stb_stepVar g hγ.le i).2.trans (mul_le_of_le_one_left (hτ ▸ hτ0) ?_)
        unfold remVar
        calc γ * Real.exp (-gridTime g i) ≤ 1 * 1 :=
            mul_le_mul hγ1 (Real.exp_le_one_iff.2 (by linarith)) (Real.exp_pos _).le zero_le_one
        _ = 1 := one_mul 1
      obtain ⟨δ, hδ⟩ : ∃ t : ℝ, t = τ ^ (5 / 12 : ℝ) := ⟨_, rfl⟩
      have hδ0 : 0 ≤ δ := hδ ▸ Real.rpow_nonneg hτ0 _
      have hτ54 : τ ^ (5 / 4 : ℝ) ≤ δ := by
        rcases eq_or_lt_of_le hτ0 with h | h
        · rw [hδ, ← h, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
        · exact hδ ▸ Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num)
      have hτδ : τ ≤ δ := by
        rcases eq_or_lt_of_le hτ0 with h | h
        · rw [← h] at hδ ⊢
          exact hδ0
        · calc τ = τ ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ δ := hδ ▸ Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num)
      have hδ1 : δ ≤ 1 := hδ ▸ Real.rpow_le_one hτ0 hτ1 (by norm_num)
      have edZ : ∀ y, p'.1 y - p.1 y = Real.sqrt v * drawAt ω i y := fun y => by
        have h := congrFun (gridX_succ_sub g γ i hin ω) y
        rw [hv]
        simpa only [Pi.sub_apply, hp, hp'] using h
      have hΔZ : ∀ y, |p'.1 y - p.1 y| ≤ δ := by
        intro y
        rw [edZ y, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        have hdr := hdraw i h1 (by omega) hin y
        rw [← hv] at hdr
        rcases eq_or_lt_of_le hv0 with h | h
        · rw [← h, Real.sqrt_zero, zero_mul]
          exact hδ0
        · calc Real.sqrt v * |drawAt ω i y| ≤ Real.sqrt v * v ^ (-(1 / 12 : ℝ)) :=
                mul_le_mul_of_nonneg_left hdr (Real.sqrt_nonneg _)
            _ = v ^ (5 / 12 : ℝ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_add h]
                norm_num
            _ ≤ δ := hδ ▸ Real.rpow_le_rpow hv0 hvτ (by norm_num)
      have hnorm : ‖p'.1 - p.1‖ ≤ δ := (pi_norm_le_iff_of_nonneg hδ0).2 fun y => by
        rw [Real.norm_eq_abs]
        exact hΔZ y
      have hVA : V ^ A₁ ≤ V ^ a₁ := by
        refine (Real.rpow_le_rpow_of_exponent_le hV1 ?_).trans_eq (Real.rpow_natCast _ _)
        rw [ha₁]
        exact Nat.le_ceil _
      have ha1 : A₁ ≤ (a₁ : ℝ) := by
        rw [ha₁]
        exact Nat.le_ceil _
      have heMc : (eM : ℝ) = eK + a₁ + 202 := by
        rw [heM]
        push_cast
        ring
      have ha10 : (0 : ℝ) ≤ a₁ := Nat.cast_nonneg _
      have hδAg : δ ≤ V ^ (-(5 * Ag / 12)) := by
        calc δ ≤ (V ^ (-Ag)) ^ (5 / 12 : ℝ) :=
              hδ ▸ Real.rpow_le_rpow hτ0 hτmesh (by norm_num)
          _ = _ := by
              rw [← Real.rpow_mul hV0.le]
              ring_nf
      have hcond : ‖p'.1 - p.1‖ + (p'.2 - p.2) < 1 / C₁ * V ^ (-A₁) * ρ := by
        have h4 : ‖p'.1 - p.1‖ + (p'.2 - p.2) ≤ 2 * δ := by
          linarith
        refine lt_of_le_of_lt h4 ?_
        have e1 : 1 / C₁ * V ^ (-A₁) * ρ = V ^ (-A₁ - aρ) / C₁ := by
          rw [hρ, sub_eq_add_neg, Real.rpow_add hV0]
          ring
        rw [e1, lt_div_iff₀ (by linarith)]
        have h5 : δ ≤ V ^ (-A₁ - aρ) * (V ^ 2)⁻¹ := by
          have e2 : V ^ (-A₁ - aρ) * (V ^ 2)⁻¹ = V ^ (-A₁ - aρ - 2) := by
            rw [Real.rpow_sub hV0 (-A₁ - aρ), Real.rpow_two, div_eq_mul_inv]
          rw [e2]
          refine hδAg.trans (Real.rpow_le_rpow_of_exponent_le hV1 ?_)
          rw [hAg]
          linarith
        have h6 : 2 * C₁ < V ^ 2 := by
          have h7 : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
          linarith
        have h8 : 0 < V ^ (-A₁ - aρ) := Real.rpow_pos_of_pos hV0 _
        calc 2 * δ * C₁ ≤ 2 * (V ^ (-A₁ - aρ) * (V ^ 2)⁻¹) * C₁ := by
              have : 0 ≤ C₁ := by linarith
              gcongr
          _ = V ^ (-A₁ - aρ) * (2 * C₁ / V ^ 2) := by ring
          _ < V ^ (-A₁ - aρ) * 1 := by
              refine mul_lt_mul_of_pos_left ?_ h8
              rwa [div_lt_one (by positivity)]
          _ = _ := mul_one _
      have hVi : V⁻¹ ≤ c₀ := by
        have h4 : 1 / c₀ ≤ V := cci.trans h𝔪V
        rw [div_le_iff₀ hc₀] at h4
        rw [inv_le_iff_one_le_mul₀ hV0]
        linarith
      have hYV : m.im ≤ V := by
        refine hYs.trans (le_trans ?_ h𝔪V)
        calc 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
          _ = 𝔪 := Real.rpow_one _
      have hpτ : p'.2 - p.2 = τ := by
        rw [hτ]
        simp only [hp, hp']
        ring
      have hrem1 : (remVar (1 / 𝔪) p.2)⁻¹ ≤ V := (congrArg Inv.inv (hshift _)).trans_le hrem
      have hpp : p.2 ≤ p'.2 := add_le_add_left (stb_time_mono g (Nat.le_succ i)) sh
      have hstp := hstep l H0 E (1 / 𝔪) m.im V ρ R p p' ν₀ hRS h𝔪i hY0
        (by rw [one_div]; exact inv_anti₀ h𝔪0 h𝔪V)
        (le_trans (by rw [div_le_one h𝔪0]; exact h𝔪1) hV1) (hVi.trans hcY) hYV
        (le_max_left _ _) hlV hrem1 hroot' hinv hcap hρ0 hρle hpp
        hcond (jj + 1) (by omega) x
      have eF : (fun Z => F jj i Z x x) = fun Z => Fb (Z, p.2) x x := by
        funext Z
        rw [hFdef]
        exact congrFun (congrFun (hXe Z) x) x
      have eH : stageHess (F jj i) p.1 x x = comparisonStep_quad Fb p x x := by
        rw [← stageHess_eq_quad]
        ext y y'
        simp only [stageHess, of_apply, eF]
      have hje' : (∀ y, ‖fderiv ℝ (fun Z => Fb (Z, p.2) x x) p.1 (Pi.single y 1)‖ ≤
            Kc * V ^ eK) ∧ ∀ y y', ‖comparisonStep_quad Fb p x x y y'‖ ≤ Kc * V ^ eK := by
        have e' : (fun Z => stageObsFn E 𝔪 γ 𝔟 ρ m g (oneCell ℰ) k ω r
            (displacement_obsV m.im γ 𝔟 s₀ (jj + 1)) i Z x x) = fun Z => Fb (Z, p.2) x x := by
          funext Z
          exact congrFun (congrFun (hXe Z) x) x
        rw [e'] at hje
        exact ⟨hje.2.1, hje.2.2⟩
      have elin : lin i jj x = ∑ y, ((p'.1 y - p.1 y : ℝ) : ℂ) *
          comparisonStep_lin Fb p y x x := by
        simp only [hlin, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [eF, edZ y, hv]
        simp only [comparisonStep_lin, of_apply, hp]
        push_cast
        ring
      have echs : chs i jj x = (1 / 2 : ℂ) * ((fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ
            (comparisonStep_quad Fb p x x *ᵥ fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))) -
          (((remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2) / 2 : ℝ) : ℂ) *
            (comparisonStep_quad Fb p x x).trace := by
        have ev : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = v := by
          rw [hv, hshift, hshift]
          exact (stb_stepVar_eq g _ i).symm
        have edZ' : (fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) =
            ((Real.sqrt v : ℝ) : ℂ) • fun y => ((drawAt ω i y : ℝ) : ℂ) := by
          funext y
          rw [edZ y]
          simp only [Pi.smul_apply, smul_eq_mul]
          push_cast
          ring
        have hsq : ((Real.sqrt v : ℝ) : ℂ) * ((Real.sqrt v : ℝ) : ℂ) = (v : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt hv0]
        rw [ev, edZ', mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, hsq]
        simp only [hchs, ← hv]
        rw [show gridX g γ i ω = p.1 from rfl, eH]
        simp only [smul_eq_mul]
        push_cast
        ring
      dsimp only at hstp
      rw [← hFb] at hstp
      rw [← elin, ← echs, hpτ] at hstp
      have hV200 : (l : ℝ) ^ (400 : ℕ) = V ^ 200 := by rw [hVdef, ← pow_mul]
      have hdh : d.h ≤ 1 := by
        have e' : d.h = m.im ^ 3 * (γ / 𝔪) * Real.exp (-gridTime g i) := by
          rw [hd]
          change m.im ^ 2 * remVar γ (gridTime g i) / (𝔪 / m.im) = _
          simp only [remVar]
          field_simp
        have h1 : γ / 𝔪 ≤ (1 / 𝔪) ^ 2 := by
          rw [div_le_iff₀ h𝔪0]
          have e1 : (1 / 𝔪) ^ 2 * 𝔪 = 1 / 𝔪 := by field_simp
          rw [e1, le_div_iff₀ h𝔪0]
          exact hγ𝔪
        rw [e']
        refine le_trans ?_ (hhh _ ht0)
        gcongr
      have hbd : ∀ j', 0 ≤ displacementDrift_V R j' d x ∧ displacementDrift_V R j' d x ≤ V ^ 200 :=
        fun j' => ⟨displacementTests_V_nonneg d hrs.2.1 hrs.1.le _ _ _,
          (displacementTests_V_le hrs hdh (le_max_left _ _) _ _).trans_eq hV200⟩
      obtain ⟨a1, ha1d⟩ : ∃ t : ℝ, t = displacementDrift_V R (jj + 1) (D (i + 1)) x := ⟨_, rfl⟩
      have hFp' : Fb p' x x = (a1 : ℂ) := by
        rw [ha1d, hD1lib, hFb]
        simp only [baseObsFn, displacementDrift_obs, diagonal_apply_eq]
      have hFp : Fb p x x = (displacementDrift_V R (jj + 1) d x : ℂ) := by
        rw [hFb]
        simp only [baseObsFn, displacementDrift_obs, diagonal_apply_eq]
        rw [hνp, ← hdlib]
      have ha10' : 0 ≤ a1 := by
        rw [ha1d, hD1]
        refine displacementTests_V_nonneg _ ?_ ?_ _ _ _
        · change 0 < 𝔪 / m.im
          have := mul_pos hγ hY0
          positivity
        · change 0 ≤ m.im ^ 2 * remVar γ (gridTime g (i + 1))
          exact mul_nonneg (sq_nonneg _) (mul_nonneg hγ.le (Real.exp_pos _).le)
      have hR0 : 0 < R := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hR'0 : 0 < R' := lt_of_lt_of_le one_pos (le_max_left _ _)
      have hw : displacementDrift_V R' (jj + 1) (D (i + 1)) x ≤ Real.exp (100 * τ) * a1 := by
        have hRR : R ≤ Real.exp (τ / 4) * R' := by
          rw [hτ]
          exact displacementTests_capLen (stb_time_mono g (Nat.le_succ i))
        have hsc := displacementTests_V_scale (D (i + 1)) hR0 hR'0 hRR (jj + 1) x (ha1d ▸ ha10')
        have e' : Real.exp (τ / 4) ^ (400 : ℕ) = Real.exp (100 * τ) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          push_cast
          ring
        rwa [e', ← ha1d] at hsc
      obtain ⟨gen, hgen⟩ : ∃ t : ℝ, t = (genM (1 / 𝔪) Fb p x x).re := ⟨_, rfl⟩
      obtain ⟨err, herr⟩ : ∃ t : ℝ, t = a1 - displacementDrift_V R (jj + 1) d x - τ * gen -
          (lin i jj x).re - (chs i jj x).re := ⟨_, rfl⟩
      have herrb : |err| ≤ 2 * C₁ * V ^ a₁ * τ ^ (5 / 4 : ℝ) := by
        have h4 : err = (Fb p' x x - Fb p x x - (τ : ℂ) * genM (1 / 𝔪) Fb p x x - lin i jj x -
            chs i jj x).re := by
          rw [herr, hgen, hFp', hFp]
          simp only [Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul]
        rw [h4]
        refine (Complex.abs_re_le_norm _).trans (hstp.trans ?_)
        have h5 : ‖p'.1 - p.1‖ ^ 3 ≤ τ ^ (5 / 4 : ℝ) := by
          refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 3).trans_eq ?_
          rw [hδ, ← Real.rpow_natCast, ← Real.rpow_mul hτ0]
          norm_num
        have h6 : τ ^ (3 / 2 : ℝ) ≤ τ ^ (5 / 4 : ℝ) := by
          rcases eq_or_lt_of_le hτ0 with h | h
          · rw [← h, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
          · exact Real.rpow_le_rpow_of_exponent_ge h hτ1 (by norm_num)
        have h7 : 0 ≤ C₁ := by linarith
        have h8 : 0 ≤ V ^ A₁ := Real.rpow_nonneg hV0.le _
        have h9 : 0 ≤ τ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hτ0 _
        have h10 : 0 ≤ ‖p'.1 - p.1‖ ^ 3 := pow_nonneg (norm_nonneg _) _
        calc C₁ * V ^ A₁ * (‖p'.1 - p.1‖ ^ 3 + τ ^ (3 / 2 : ℝ))
            ≤ C₁ * V ^ a₁ * (τ ^ (5 / 4 : ℝ) + τ ^ (5 / 4 : ℝ)) := by gcongr
          _ = 2 * C₁ * V ^ a₁ * τ ^ (5 / 4 : ℝ) := by ring
      have hcard : (Fintype.card (Site l) : ℝ) ≤ V := by
        rw [stb_card]
        exact hlV
      have hKv0 : 0 ≤ Kc * V ^ eK := mul_nonneg hKc0 (pow_nonneg hV0.le _)
      have hdZn : ∀ y, ‖((p'.1 y - p.1 y : ℝ) : ℂ)‖ ≤ δ := fun y => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact hΔZ y
      have hlinb : |(lin i jj x).re| ≤ V * δ * (Kc * V ^ eK) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [elin]
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => δ * (Kc * V ^ eK))
          fun y _ => ?_).trans ?_)
        · rw [norm_mul]
          exact mul_le_mul (hdZn y) (hje'.1 y) (norm_nonneg _) hδ0
        · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hδ0 hKv0)
      have hchsb : |(chs i jj x).re| ≤ V ^ 2 * δ * (Kc * V ^ eK) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [echs]
        refine (norm_sub_le _ _).trans ?_
        have hq : ‖(fun y => ((p'.1 y - p.1 y : ℝ) : ℂ)) ⬝ᵥ (comparisonStep_quad Fb p x x *ᵥ
              fun y => ((p'.1 y - p.1 y : ℝ) : ℂ))‖ ≤ V * (δ * (V * ((Kc * V ^ eK) * δ))) := by
          unfold dotProduct mulVec
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
            (g := fun _ => δ * (V * ((Kc * V ^ eK) * δ))) fun y _ => ?_).trans ?_)
          · rw [norm_mul]
            refine mul_le_mul (hdZn y) ?_ (norm_nonneg _) hδ0
            unfold dotProduct
            refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
              (g := fun _ => (Kc * V ^ eK) * δ) fun y' _ => ?_).trans ?_)
            · rw [norm_mul]
              exact mul_le_mul (hje'.2 y y') (hdZn y') (norm_nonneg _) hKv0
            · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hKv0 hδ0)
          · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right hcard
              (mul_nonneg hδ0 (mul_nonneg hV0.le (mul_nonneg hKv0 hδ0)))
        have htr : ‖(comparisonStep_quad Fb p x x).trace‖ ≤ V * (Kc * V ^ eK) := by
          unfold Matrix.trace
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => Kc * V ^ eK)
            fun y _ => hje'.2 y y).trans ?_)
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hcard hKv0
        have ev : remVar (1 / 𝔪) p.2 - remVar (1 / 𝔪) p'.2 = v := by
          rw [hv, hshift, hshift]
          exact (stb_stepVar_eq g _ i).symm
        rw [norm_mul, norm_mul, ev, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by linarith : 0 ≤ v / 2), show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
        have h4 : v ≤ δ := hvτ.trans hτδ
        have h5 : δ * δ ≤ δ := mul_le_of_le_one_right hδ0 hδ1
        have h6 : V ≤ V ^ 2 := le_self_pow₀ hV1 two_ne_zero
        have h7 : V * (δ * (V * ((Kc * V ^ eK) * δ))) ≤ V ^ 2 * δ * (Kc * V ^ eK) := by
          have e' : V * (δ * (V * ((Kc * V ^ eK) * δ))) =
              V ^ 2 * (δ * δ) * (Kc * V ^ eK) := by ring
          rw [e']
          gcongr
        have h8 : v / 2 * (V * (Kc * V ^ eK)) ≤ δ / 2 * (V ^ 2 * (Kc * V ^ eK)) := by
          gcongr
        have h9 := (mul_le_mul_of_nonneg_left htr (by linarith : 0 ≤ v / 2)).trans h8
        have h10 := mul_le_mul_of_nonneg_left (hq.trans h7) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have hε1' : ε ≤ 1 := hε1.trans (min_le_left _ _)
      have hgenc : |gen - (-(((jj + 1 : ℕ) : ℝ) + 200) * displacementDrift_V R (jj + 1) d x +
          ((jj + 1 : ℕ) : ℝ) * displacementDrift_V R (jj + 1 + 1) d x)| ≤ ε := by
        refine le_trans ?_ hco'
        refine le_trans (le_of_eq ?_) (Complex.abs_re_le_norm _)
        rw [hgen, Complex.sub_re, Complex.ofReal_re]
      have hj' : ((jj + 1 : ℕ) : ℝ) ≤ n₀ := by exact_mod_cast hjj
      have hj0 : (0 : ℝ) ≤ ((jj + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have hV200' : (1 : ℝ) ≤ V ^ 200 := one_le_pow₀ hV1
      have hgenb : |gen| ≤ (2 * n₀ + 201) * V ^ 200 := by
        have h4 := abs_le.1 hgenc
        have h5 := hbd (jj + 1)
        have h6 := hbd (jj + 1 + 1)
        have h7 : ((jj + 1 : ℕ) : ℝ) * displacementDrift_V R (jj + 1 + 1) d x ≤ n₀ * V ^ 200 :=
          mul_le_mul hj' h6.2 h6.1 (Nat.cast_nonneg _)
        have h8 : (((jj + 1 : ℕ) : ℝ) + 200) * displacementDrift_V R (jj + 1) d x ≤
            (n₀ + 200) * V ^ 200 := mul_le_mul (by linarith) h5.2 h5.1 (by linarith)
        have h9 : 0 ≤ ((jj + 1 : ℕ) : ℝ) * displacementDrift_V R (jj + 1 + 1) d x :=
          mul_nonneg hj0 h6.1
        have h10 : 0 ≤ (((jj + 1 : ℕ) : ℝ) + 200) * displacementDrift_V R (jj + 1) d x :=
          mul_nonneg (by linarith) h5.1
        have h11 : 0 ≤ (n₀ : ℝ) * V ^ 200 := mul_nonneg (Nat.cast_nonneg _) (by linarith)
        rw [abs_le]
        constructor
        · linarith [h4.1]
        · linarith [h4.2]
      have hdiff : |a1 - displacementDrift_V R (jj + 1) d x| ≤ δ * (Mc * V ^ eM) := by
        have e' : a1 - displacementDrift_V R (jj + 1) d x =
            τ * gen + (lin i jj x).re + (chs i jj x).re + err := by
          rw [herr]
          ring
        have hgb : |τ * gen| ≤ δ * ((2 * n₀ + 201) * V ^ eM) := by
          rw [abs_mul, abs_of_nonneg hτ0]
          refine mul_le_mul hτδ (hgenb.trans ?_) (abs_nonneg _) hδ0
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) (by positivity)
        have hKe : V ^ 2 * (Kc * V ^ eK) ≤ Kc * V ^ eM := by
          have e1 : V ^ 2 * (Kc * V ^ eK) = Kc * V ^ (eK + 2) := by
            rw [pow_add]
            ring
          rw [e1]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) hKc0
        have hlb : |(lin i jj x).re| ≤ δ * (Kc * V ^ eM) := by
          refine hlinb.trans ?_
          have h4 : V * (Kc * V ^ eK) ≤ V ^ 2 * (Kc * V ^ eK) :=
            mul_le_mul_of_nonneg_right (le_self_pow₀ hV1 two_ne_zero) hKv0
          calc V * δ * (Kc * V ^ eK) = δ * (V * (Kc * V ^ eK)) := by ring
            _ ≤ δ * (Kc * V ^ eM) := mul_le_mul_of_nonneg_left (h4.trans hKe) hδ0
        have hcb : |(chs i jj x).re| ≤ δ * (Kc * V ^ eM) := by
          refine hchsb.trans ?_
          calc V ^ 2 * δ * (Kc * V ^ eK) = δ * (V ^ 2 * (Kc * V ^ eK)) := by ring
            _ ≤ δ * (Kc * V ^ eM) := mul_le_mul_of_nonneg_left hKe hδ0
        have heb : |err| ≤ δ * (2 * C₁ * V ^ eM) := by
          refine herrb.trans ?_
          have h4 : 2 * C₁ * V ^ a₁ ≤ 2 * C₁ * V ^ eM :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hV1 (by omega)) (by linarith)
          rw [mul_comm δ]
          exact mul_le_mul h4 hτ54 (Real.rpow_nonneg hτ0 _)
            (mul_nonneg (by linarith) (pow_nonneg hV0.le _))
        have e2 : δ * (Mc * V ^ eM) = δ * ((2 * n₀ + 201) * V ^ eM) + δ * (Kc * V ^ eM) +
            δ * (Kc * V ^ eM) + δ * (2 * C₁ * V ^ eM) + δ * V ^ eM := by
          rw [hMc]
          ring
        have h5 : 0 ≤ δ * V ^ eM := mul_nonneg hδ0 (pow_nonneg hV0.le _)
        rw [e', e2]
        have h6 := abs_add_le (τ * gen + (lin i jj x).re + (chs i jj x).re) err
        have h7 := abs_add_le (τ * gen + (lin i jj x).re) (chs i jj x).re
        have h8 := abs_add_le (τ * gen) (lin i jj x).re
        linarith
      have hsm : 100 * |a1 - displacementDrift_V R (jj + 1) d x| + 10 ^ 4 * τ * a1 ≤ 1 / V := by
        have h4 : a1 ≤ V ^ 200 + |a1 - displacementDrift_V R (jj + 1) d x| := by
          have := le_abs_self (a1 - displacementDrift_V R (jj + 1) d x)
          have := (hbd (jj + 1)).2
          linarith
        have h5 : V ^ 200 ≤ V ^ eM := pow_le_pow_right₀ hV1 (by omega)
        have h6 : 100 * |a1 - displacementDrift_V R (jj + 1) d x| + 10 ^ 4 * τ * a1 ≤
            δ * (V ^ eM * (200 * Mc + 10 ^ 4)) := by
          have h7 : 10 ^ 4 * τ * a1 ≤
              10 ^ 4 * τ * (V ^ 200 + |a1 - displacementDrift_V R (jj + 1) d x|) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
          have h8 : 10 ^ 4 * τ * |a1 - displacementDrift_V R (jj + 1) d x| ≤
              100 * |a1 - displacementDrift_V R (jj + 1) d x| :=
            mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          have h9 : 10 ^ 4 * τ * V ^ 200 ≤ 10 ^ 4 * δ * V ^ eM :=
            mul_le_mul (mul_le_mul_of_nonneg_left hτδ (by norm_num)) h5 (pow_nonneg hV0.le _)
              (mul_nonneg (by norm_num) hδ0)
          have e1 : δ * (V ^ eM * (200 * Mc + 10 ^ 4)) =
              200 * (δ * (Mc * V ^ eM)) + 10 ^ 4 * δ * V ^ eM := by ring
          rw [e1]
          linarith
        refine h6.trans ?_
        have h7 : V ^ eM * (200 * Mc + 10 ^ 4) ≤ V ^ (eM + 1) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (cMc.trans h𝔪V) (pow_nonneg hV0.le _)
        have h8 : δ * V ^ (eM + 1) ≤ V ^ (-1 : ℝ) := by
          rw [← Real.rpow_natCast V (eM + 1)]
          refine (mul_le_mul_of_nonneg_right hδAg (Real.rpow_nonneg hV0.le _)).trans ?_
          rw [← Real.rpow_add hV0]
          refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
          rw [hAg]
          push_cast
          linarith
        rw [Real.rpow_neg_one, ← one_div] at h8
        exact (mul_le_mul_of_nonneg_left h7 hδ0).trans h8
      have herr' : err ≤ τ / V := by
        refine (le_abs_self _).trans (herrb.trans ?_)
        have e1 : τ ^ (5 / 4 : ℝ) = τ * τ ^ (1 / 4 : ℝ) := by
          rcases eq_or_lt_of_le hτ0 with h | h
          · rw [← h, Real.zero_rpow (by norm_num), zero_mul]
          · rw [show (5 / 4 : ℝ) = 1 + 1 / 4 by norm_num, Real.rpow_add h, Real.rpow_one]
        have h4 : τ ^ (1 / 4 : ℝ) ≤ V ^ (-(Ag / 4)) := by
          calc τ ^ (1 / 4 : ℝ) ≤ (V ^ (-Ag)) ^ (1 / 4 : ℝ) :=
                Real.rpow_le_rpow hτ0 hτmesh (by norm_num)
            _ = _ := by
                rw [← Real.rpow_mul hV0.le]
                ring_nf
        have h5 : 2 * C₁ * V ^ a₁ * τ ^ (1 / 4 : ℝ) ≤ 1 / V := by
          have h6 : 2 * C₁ * V ^ a₁ ≤ V ^ (a₁ + 1) := by
            rw [pow_succ']
            refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hV0.le _)
            have := cC1.trans h𝔪V
            linarith
          refine (mul_le_mul h6 h4 (Real.rpow_nonneg hτ0 _) (pow_nonneg hV0.le _)).trans ?_
          rw [← Real.rpow_natCast V (a₁ + 1), ← Real.rpow_add hV0, one_div, ← Real.rpow_neg_one]
          refine Real.rpow_le_rpow_of_exponent_le hV1 ?_
          rw [hAg]
          push_cast
          linarith
        calc 2 * C₁ * V ^ a₁ * τ ^ (5 / 4 : ℝ) =
              τ * (2 * C₁ * V ^ a₁ * τ ^ (1 / 4 : ℝ)) := by
              rw [e1]
              ring
          _ ≤ τ * (1 / V) := mul_le_mul_of_nonneg_left h5 hτ0
          _ = τ / V := by ring
      have hfin := displacementTests_step_real (j := ((jj + 1 : ℕ) : ℝ)) (τ := τ) (V := V)
        (ε := ε) (a := a1) (b0 := displacementDrift_V R (jj + 1) d x)
        (b1 := displacementDrift_V R (jj + 1 + 1) d x)
        (w := displacementDrift_V R' (jj + 1) (D (i + 1)) x) (gen := gen)
        (lin := (lin i jj x).re) (chaos := (chs i jj x).re) (err := err) hτ0 hτ100 ha10'
        (by rw [herr]; ring) (by have := (abs_le.1 hgenc).2; linarith) herr' hsm hw
      exact hfin
    intro e₁ e₂ he1 he12 he2 j hj1 hj2 x
    obtain ⟨jj, rfl⟩ : ∃ jj, j = jj + 1 := ⟨j - 1, by omega⟩
    have hjj : jj < n₀ := by omega
    obtain ⟨W, hW⟩ : ∃ W : ℕ → ℝ, W = fun i =>
        displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x := ⟨_, rfl⟩
    obtain ⟨Dr, hDr⟩ : ∃ Dr : ℕ → ℝ, Dr = fun i => (gridTime g (i + 1) - gridTime g i) *
        (-(((jj + 1 : ℕ) : ℝ) + 100) *
            displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
          ((jj + 1 : ℕ) : ℝ) *
            displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) (D i) x) := ⟨_, rfl⟩
    have hle : ∑ i ∈ Finset.Ico e₁ e₂, (W (i + 1) - W i) ≤ ∑ i ∈ Finset.Ico e₁ e₂,
        (Dr i + (lin i jj x).re + (chs i jj x).re +
          (gridTime g (i + 1) - gridTime g i) * (ε + 2 / V)) := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      have h := hnodes i (he1.trans hi1) (lt_of_lt_of_le hi2 he2) jj hjj x
      simp only [hW, hDr]
      linarith
    rw [stb_tele W he12, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Complex.re_sum, ← Complex.re_sum, ← Finset.sum_mul, stb_tele (gridTime g) he12] at hle
    have hb : e₂ ≤ k r + stageStop (OK ℰ ω) k r := by omega
    have hlinsum : (∑ i ∈ Finset.Ico e₁ e₂, lin i jj x).re ≤ tol := by
      have h := hprim _ (hmem jj hjj) e₁ e₂ he1 he12 hb
      have e' : ∑ i ∈ Finset.Ico e₁ e₂, lin i jj x =
          gridPrimitive g γ (F jj) ω e₁ e₂ x x := by
        simp only [gridPrimitive, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, of_apply, hlin]
      rw [e']
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
        ((rowNode_entry_le_opNorm _ x x).trans ?_))
      rw [hFdef]
      exact h
    have hchsum : (∑ i ∈ Finset.Ico e₁ e₂, chs i jj x).re ≤ tol := by
      have h := hchaos _ (hmem jj hjj) e₁ e₂ he1 he12 hb x x
      refine (Complex.re_le_norm _).trans (le_trans (le_of_eq ?_) h)
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hchs, hFdef]
    have htime : gridTime g e₂ - gridTime g e₁ ≤ 2 * L₀ := by
      obtain ⟨-, hdur⟩ := stb_stage g hdiv hr h𝔟1.le h𝔪1 hγ h63
      have h1 := stb_time_mono g (he2.trans hek)
      have h2 := stb_time_mono g he1
      linarith
    have htime0 : 0 ≤ gridTime g e₂ - gridTime g e₁ := sub_nonneg.2 (stb_time_mono g he12)
    have herrs : (gridTime g e₂ - gridTime g e₁) * (ε + 2 / V) ≤ η / 2 := by
      have h1 : ε ≤ η / (8 * L₀) := hε1.trans (min_le_right _ _)
      have h2 : 2 * L₀ * ε ≤ η / 4 := by
        rw [le_div_iff₀ (by positivity)] at h1
        linarith
      have h3 : 2 * L₀ * (2 / V) ≤ η / 4 := by
        have h4 : 16 * L₀ / η ≤ V := cL.trans h𝔪V
        rw [div_le_iff₀ hη] at h4
        have e' : 2 * L₀ * (2 / V) = 4 * L₀ / V := by ring
        rw [e', div_le_iff₀ hV0]
        linarith
      have h5 : 0 ≤ ε + 2 / V := add_nonneg hε0 (div_nonneg (by norm_num) hV0.le)
      have h6 := mul_le_mul_of_nonneg_right htime h5
      linarith
    have hDsum : ∑ i ∈ Finset.Ico e₁ e₂, (gridTime g (i + 1) - gridTime g i) *
          (-(((jj + 1 : ℕ) : ℝ) + 100) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1) (D i) x +
            ((jj + 1 : ℕ) : ℝ) *
              displacementDrift_V (capLen 𝔟 s₀ (gridTime g i)) (jj + 1 + 1) (D i) x) =
        ∑ i ∈ Finset.Ico e₁ e₂, Dr i := by simp only [hDr]
    rw [hDsum]
    have e1 : W e₁ = displacementDrift_V (capLen 𝔟 s₀ (gridTime g e₁)) (jj + 1) (D e₁) x := by
      rw [hW]
    have e2 : W e₂ = displacementDrift_V (capLen 𝔟 s₀ (gridTime g e₂)) (jj + 1) (D e₂) x := by
      rw [hW]
    have htol2 : tol + tol + η / 2 = η := by
      rw [htol]
      ring
    linarith

end AndersonEdge
