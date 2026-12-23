module

public import Anderson2D.Stage.StartTests
public import Anderson2D.Stage.Window

/-!
# The probability of the start tests

The successful history of Section 13 together with the start tests on `[s₀/2, s₀]` has probability
at least `1 − 2𝔪^{−D_*}`, in the quantifier order of the Section 13 output.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free

noncomputable section

namespace Anderson2D.Stage

/-! ### The grid clock -/

section Clock

variable {n : ℕ}

/-- The node times along `ℕ` increase. -/
private theorem sp_time_mono (g : GridNodes n) {a b : ℕ} (h : a ≤ b) :
    gridTime g a ≤ gridTime g b :=
  g.strictMono.monotone (Fin.mk_le_mk.2 (min_le_min_right n h))

/-- The node `0` is at time `0`. -/
private theorem sp_time_zero (g : GridNodes n) : gridTime g 0 = 0 := by
  simp only [gridTime]
  rw [← g.time_zero]
  congr 1

/-- The node times are nonnegative. -/
private theorem sp_time_nonneg (g : GridNodes n) (k : ℕ) : 0 ≤ gridTime g k := by
  rw [← sp_time_zero g]
  exact sp_time_mono g (Nat.zero_le k)

/-- The node times are at most the final time. -/
private theorem sp_time_le (g : GridNodes n) (j : ℕ) : gridTime g j ≤ g.time (Fin.last n) :=
  g.strictMono.monotone (Fin.le_last _)

/-- The steps of the grid sum to its final time. -/
private theorem sp_time_sum (g : GridNodes n) :
    ∑ j ∈ Finset.range n, (gridTime g (j + 1) - gridTime g j) = g.time (Fin.last n) := by
  rw [Finset.sum_range_sub (fun j => gridTime g j), sp_time_zero, sub_zero]
  simp only [gridTime]
  congr 1
  ext
  simp

/-- `0 ≤ v_j ≤ β_{s_j}(s_{j+1} − s_j)`. -/
private theorem sp_stepVar (g : GridNodes n) {γ : ℝ} (hγ : 0 ≤ γ) (j : ℕ) :
    0 ≤ g.stepVarN γ j ∧
      g.stepVarN γ j ≤ remVar γ (gridTime g j) * (gridTime g (j + 1) - gridTime g j) := by
  have hΔ : 0 ≤ gridTime g (j + 1) - gridTime g j :=
    sub_nonneg.2 (sp_time_mono g (Nat.le_succ j))
  have hβ : 0 ≤ remVar γ (gridTime g j) := mul_nonneg hγ (Real.exp_pos _).le
  unfold GridNodes.stepVarN
  split_ifs with hj
  · have e1 : gridTime g j = g.time (⟨j, hj⟩ : Fin n).castSucc := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left hj.le]
    have e2 : gridTime g (j + 1) = g.time (⟨j, hj⟩ : Fin n).succ := by
      simp only [gridTime]
      congr 1
      ext
      simp [min_eq_left (Nat.succ_le_of_lt hj)]
    simp only [GridNodes.stepVar]
    rw [← e1, ← e2]
    set a := gridTime g j
    set b := gridTime g (j + 1)
    simp only [remVar]
    have hb : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by
      have := Real.add_one_le_exp (-(b - a))
      linarith
    have h2 : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have hc : 0 ≤ γ * Real.exp (-a) := mul_nonneg hγ (Real.exp_pos _).le
    rw [hb]
    constructor
    · have := mul_nonneg hc (sub_nonneg.2 h2)
      linarith
    · have := mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(b - a)) ≤ b - a by linarith) hc
      linarith
  · exact ⟨le_rfl, mul_nonneg hβ hΔ⟩

/-- A sum over the nodes before `min(t, n)` of terms at most `K Δs_j` is at most `K T` when the
final time is at most `T`. -/
private theorem sp_cap_sum (g : GridNodes n) (f : ℕ → ℝ) (t : ℕ) {K T : ℝ} (hK : 0 ≤ K)
    (hT : g.time (Fin.last n) ≤ T)
    (hf : ∀ j, j < min t n → f j ≤ K * (gridTime g (j + 1) - gridTime g j)) :
    ∑ j ∈ Finset.range (min t n), f j ≤ K * T := by
  calc ∑ j ∈ Finset.range (min t n), f j ≤
        ∑ j ∈ Finset.range (min t n), K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum fun j hj => hf j (Finset.mem_range.1 hj)
    _ ≤ ∑ j ∈ Finset.range n, K * (gridTime g (j + 1) - gridTime g j) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_subset_range.2 (min_le_right _ _)) fun j _ _ =>
          mul_nonneg hK (sub_nonneg.2 (sp_time_mono g (Nat.le_succ j)))
    _ = K * g.time (Fin.last n) := by rw [← Finset.mul_sum, sp_time_sum]
    _ ≤ K * T := mul_le_mul_of_nonneg_left hT hK

end Clock

variable {l : ℕ} [NeZero l]

/-! ### The node conditions give a good node -/

/-- Scaling a nonnegative form. -/
private theorem sp_smul_mono {A : Matrix (Site l) (Site l) ℝ} (hA : LoewnerLe 0 A) {s t : ℝ}
    (hst : s ≤ t) : LoewnerLe (s • A) (t • A) := by
  intro f
  have h := hA f
  rw [Matrix.zero_mulVec, dotProduct_zero] at h
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hst h

/-- The reference form `𝓛̄_s` of (13.1) is nonnegative. -/
private theorem sp_refL_nonneg {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ}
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

/-- The margin of a node follows from (13.3) with error at most `min(1, c_g)/8`. -/
private theorem sp_margin {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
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
  have hR := sp_refL_nonneg h𝔪 hcg hm hgap hp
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
  · exact (sp_smul_mono hR (by linarith : (7 / 8 : ℝ) ≤ 1 - η) f).trans (h2 f)
  · exact (h3 f).trans (sp_smul_mono hR (by linarith : 1 + η ≤ 9 / 8) f)

section Path

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- The continued positive solution at a node is a positive root of (4.2) at that node. -/
private theorem sp_pathRoot (E γ ρ : ℝ) (m : ℂ) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs)
    (k : ℕ) {ν : Site l → ℂ} (h : rootPath E γ ρ m g ω k = some ν) :
    IsPositiveRoot (respHam (gridX g γ k ω)) E (remVar γ (gridTime g k)) ν := by
  cases k with
  | zero => exact (contStep_spec h).1
  | succ k =>
    simp only [rootPath] at h
    obtain ⟨ν', -, h2⟩ := Option.bind_eq_some_iff.1 h
    exact (contStep_spec h2).1

omit [∀ k, MeasurableSpace (Ωs k)] in
/-- At a node where the node conditions of §13.9 hold with error `Δ ≤ min(1, c_g)/8`, the node is
good (the margin of the comparison claim holds). -/
private theorem sp_node {𝔪 : ℝ} (h𝔪 : 0 < 𝔪) {E : ℝ} {m : ℂ} {cg Cg : ℝ} (hcg : 0 < cg)
    (hm : FreeRoot l E (1 / 𝔪) m) (hgap : FreeGapHyp l 𝔪 E m cg Cg) {ρ Δ Bs : ℝ}
    (hΔ : Δ ≤ min 1 cg / 8) (g : GridNodes n) (ω : GridSpace (Site l) n Ωs) (j : ℕ)
    (h : LateNode E 𝔪 ρ Δ Bs m g ω j) : comparisonStep_good E 𝔪 cg ρ m g ω j := by
  obtain ⟨hs, h1, h2, h3, -⟩ := h
  obtain ⟨ν, hν⟩ := Option.isSome_iff_exists.1 hs
  have hr := sp_pathRoot E (1 / 𝔪) ρ m g ω j hν
  rw [hν, Option.getD_some] at h1 h2 h3
  refine ⟨hs, ?_⟩
  rw [hν, Option.getD_some]
  exact sp_margin h𝔪 hcg hm hgap (sp_time_nonneg g j) hr hΔ h1 h2 h3

end Path

/-! ### Thresholds -/

/-- The error `ε ≤ b₊(s)` of (13.4) at `s ≥ d₀ log 𝔟/2` with `d₀ = 10⁻¹⁰` is at most
`𝔟^{−d₀/20}` once `3 log Y ≤ d₀ log 𝔟/4`, `B_* log 𝔪 ≤ 𝔪^{1/2}` and `5 ≤ 𝔟^{d₀/80}`. -/
private theorem sp_eps_small {ε Bs Y 𝔪 𝔟 s : ℝ} (hBs : 0 < Bs) (hY1 : 1 ≤ Y)
    (hY𝔪 : Y ≤ Real.log 𝔪) (h𝔪 : 2 ≤ 𝔪) (h𝔟 : 1 ≤ 𝔟) (h𝔟𝔪 : 𝔟 ≤ 2 * 𝔪)
    (hs : (1e-10 : ℝ) * Real.log 𝔟 / 2 ≤ s) (hlog : 3 * Real.log Y ≤ (1e-10 : ℝ) * Real.log 𝔟 / 4)
    (hBsm : Bs * Real.log 𝔪 ≤ 𝔪 ^ (1 / 2 : ℝ)) (h5 : 5 ≤ 𝔟 ^ ((1e-10 : ℝ) / 80))
    (hε : ε ≤ envPlus Bs (1 / (1 / 𝔪 * Y)) Y (3 * Real.log Y) s) :
    ε ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) := by
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY0 : 0 < Y := by linarith
  set w := 𝔟 ^ (-((1e-10 : ℝ) / 16)) with hw
  have h1 : Bs / (1 / (1 / 𝔪 * Y)) ≤ w := by
    have e : Bs / (1 / (1 / 𝔪 * Y)) = Bs * Y / 𝔪 := by field_simp
    rw [e, div_le_iff₀ h𝔪0]
    have hm2 : 𝔪 ^ (-((1e-10 : ℝ) / 8)) ≤ w := by
      have h2m : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        nlinarith
      have := Real.rpow_le_rpow_of_nonpos h𝔟0 h2m (by norm_num : -((1e-10 : ℝ) / 16) ≤ 0)
      rw [← Real.rpow_mul h𝔪0.le] at this
      convert this using 2
      norm_num
    have hm3 : 𝔪 ^ (1 / 2 : ℝ) ≤ 𝔪 ^ (-((1e-10 : ℝ) / 8)) * 𝔪 := by
      have e2 : 𝔪 ^ (-((1e-10 : ℝ) / 8)) * 𝔪 = 𝔪 ^ (1 - (1e-10 : ℝ) / 8) := by
        rw [Real.rpow_sub h𝔪0, Real.rpow_one, Real.rpow_neg h𝔪0.le]
        field_simp
      rw [e2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have hBY : Bs * Y ≤ Bs * Real.log 𝔪 := mul_le_mul_of_nonneg_left hY𝔪 hBs.le
    nlinarith
  have h2 : 4 * Y ^ (-4 : ℝ) * Real.exp (-(s - 3 * Real.log Y) / 4) ≤ 4 * w := by
    have hY4 : Y ^ (-4 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hY1 (by norm_num)
    have hY4' : 0 ≤ Y ^ (-4 : ℝ) := Real.rpow_nonneg hY0.le _
    have he : Real.exp (-(s - 3 * Real.log Y) / 4) ≤ w := by
      rw [hw, Real.rpow_def_of_pos h𝔟0]
      exact Real.exp_le_exp.2 (by linarith)
    have he0 := Real.exp_pos (-(s - 3 * Real.log Y) / 4)
    nlinarith
  have hε5 : ε ≤ 5 * w := by
    have := hε
    simp only [envPlus] at this
    linarith
  have e3 : w = 𝔟 ^ (-((1e-10 : ℝ) / 80)) * 𝔟 ^ (-((1e-10 : ℝ) / 20)) := by
    rw [hw, ← Real.rpow_add h𝔟0]
    norm_num
  have h80 : 5 * 𝔟 ^ (-((1e-10 : ℝ) / 80)) ≤ 1 := by
    rw [Real.rpow_neg h𝔟0.le, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact h5
  have hp : 0 ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20)) := Real.rpow_nonneg h𝔟0.le _
  rw [e3] at hε5
  nlinarith

/-- `ε ≤ 𝔟^{−d₀/20}` gives `ε^{2/3} + ε ≤ 2𝔟^{−d₀/30}`. -/
private theorem sp_b2 {ε 𝔟 : ℝ} (hε0 : 0 ≤ ε) (h𝔟 : 1 ≤ 𝔟)
    (hε : ε ≤ 𝔟 ^ (-((1e-10 : ℝ) / 20))) :
    ε ^ (2 / 3 : ℝ) + ε ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
  have h𝔟0 : 0 < 𝔟 := by linarith
  have h1 : ε ^ (2 / 3 : ℝ) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
    calc ε ^ (2 / 3 : ℝ) ≤ (𝔟 ^ (-((1e-10 : ℝ) / 20))) ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow hε0 hε (by norm_num)
      _ = 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
          rw [← Real.rpow_mul h𝔟0.le]
          norm_num
  have h2 : 𝔟 ^ (-((1e-10 : ℝ) / 20)) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 30)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟 (by norm_num)
  linarith

/-- `3 log Y ≤ d₀ log 𝔟/4` when `1 ≤ Y ≤ A_b log 𝔟` and `C(1 + log u)² ≤ u` at `u = log 𝔟 ≥ 1`
with `C = 12(1 + |log A_b|)/d₀`. -/
private theorem sp_loglog {Y u Ab : ℝ} (hAb : 0 < Ab) (hY1 : 1 ≤ Y) (hYu : Y ≤ Ab * u)
    (hu : 1 ≤ u)
    (h : 12 * (1 + |Real.log Ab|) / (1e-10 : ℝ) * (1 + Real.log u) ^ 2 ≤ u ^ (1 : ℝ)) :
    3 * Real.log Y ≤ (1e-10 : ℝ) * u / 4 := by
  rw [Real.rpow_one] at h
  have hu0 : 0 < u := by linarith
  have hlY : Real.log Y ≤ Real.log Ab + Real.log u := by
    rw [← Real.log_mul hAb.ne' hu0.ne']
    exact Real.log_le_log (by linarith) hYu
  have hlu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hA : Real.log Ab ≤ |Real.log Ab| := le_abs_self _
  have hA0 : 0 ≤ |Real.log Ab| := abs_nonneg _
  have h1 : Real.log Ab + Real.log u ≤ (1 + |Real.log Ab|) * (1 + Real.log u) ^ 2 := by
    have hsq : 1 + Real.log u ≤ (1 + Real.log u) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left hsq (by linarith : (0 : ℝ) ≤ 1 + |Real.log Ab|)
    have h4 : 0 ≤ |Real.log Ab| * Real.log u := mul_nonneg hA0 hlu
    nlinarith
  have h2 : 12 * (1 + |Real.log Ab|) / (1e-10 : ℝ) * (1 + Real.log u) ^ 2 =
      (12 / (1e-10 : ℝ)) * ((1 + |Real.log Ab|) * (1 + Real.log u) ^ 2) := by ring
  rw [h2] at h
  nlinarith

/-- For `a > 0`, `C(1 + log x)² ≤ x^a` for all large `x`. -/
private theorem sp_ev (a C : ℝ) (ha : 0 < a) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → C * (1 + Real.log x) ^ 2 ≤ x ^ a := by
  have h1 : (fun x : ℝ => Real.log x ^ (2 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    isLittleO_log_rpow_rpow_atTop 2 ha
  have h2 : Real.log =o[Filter.atTop] fun x => x ^ a := isLittleO_log_rpow_atTop ha
  have h3 : (fun _ : ℝ => (1 : ℝ)) =o[Filter.atTop] fun x => x ^ a :=
    (Asymptotics.isLittleO_one_left_iff ℝ).2
      (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop ha))
  have h := (h3.add (h2.const_mul_left 2)).add h1
  have hc : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.1
    ((h.bound hc).and (Filter.eventually_ge_atTop (0 : ℝ)))
  refine ⟨x₀, fun x hx => ?_⟩
  obtain ⟨hb, hx0⟩ := hx₀ x hx
  have e : (1 : ℝ) + 2 * Real.log x + Real.log x ^ (2 : ℝ) = (1 + Real.log x) ^ 2 := by
    rw [Real.rpow_two]
    ring
  rw [e, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hx0 a)] at hb
  have hxa := Real.rpow_nonneg hx0 a
  have hC : C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  have hC1 : |C| * (1 / (|C| + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  calc C * (1 + Real.log x) ^ 2 ≤ |C| * (1 + Real.log x) ^ 2 := hC
    _ ≤ |C| * (1 / (|C| + 1) * x ^ a) := mul_le_mul_of_nonneg_left hb (abs_nonneg C)
    _ = (|C| * (1 / (|C| + 1))) * x ^ a := by ring
    _ ≤ 1 * x ^ a := mul_le_mul_of_nonneg_right hC1 hxa
    _ = x ^ a := one_mul _

/-- `ε = J₀/K ≥ 0` for the data of §13. -/
private theorem sp_eps_nonneg {E γ Y : ℝ} (hγ : 0 ≤ γ) (hY : 0 ≤ Y) (p : (Site l → ℝ) × ℝ)
    (ν : Site l → ℂ) : 0 ≤ (clData E γ Y p ν).J 0 / (clData E γ Y p ν).m := by
  set d := clData E γ Y p ν with hd
  have hm : 0 ≤ d.m := by
    change 0 ≤ 1 / (γ * Y)
    positivity
  have hβ : 0 ≤ d.β := by
    change 0 ≤ Y ^ 2 * remVar γ p.2
    exact mul_nonneg (sq_nonneg Y) (mul_nonneg hγ (Real.exp_pos _).le)
  refine div_nonneg (Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ => ?_) hm
  have hmass : 0 ≤ d.mass b := mul_nonneg (div_nonneg hβ hm) (sq_nonneg _)
  have hrho : 0 ≤ d.rho a b := mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  exact mul_nonneg (mul_nonneg hmass (pow_nonneg hrho _)) (sq_nonneg _)

/-! ### The normalization `U_r^{−1/2}` of (13.14) -/

/-- The counting projection onto constants is idempotent and symmetric. -/
private theorem sp_constProj :
    constProj (l := l) * constProj = constProj ∧ (constProj (l := l))ᵀ = constProj := by
  have hN : (Fintype.card (Site l) : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · ext a b
    rw [Matrix.mul_apply]
    simp only [constProj, of_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · ext a b
    simp [constProj]

/-- For a real symmetric `U ≽ 0` that kills constants and is invertible on the range of `Π₀`,
the pseudo-inverse root `W = f(U)`, `f(t) = (√t)⁻¹` (`f(0) = 0`), is symmetric and
`W² = U⁻¹` on the range of `Π₀` (the normalization of (13.14) [cl:primitive]). -/
private theorem sp_invRoot {U : Matrix (Site l) (Site l) ℝ} (hU : Uᵀ = U) (hU0 : LoewnerLe 0 U)
    (hUP : U * constProj = 0) (hdet : IsUnit (U + constProj).det) :
    (cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U)ᵀ = cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U ∧
      cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U * cfc (fun t : ℝ => (Real.sqrt t)⁻¹) U =
        offConstInv U := by
  have hsa : IsSelfAdjoint U := by
    change star U = U
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial, hU]
  have hc : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ U) := fun f =>
    U.finite_real_spectrum.continuousOn f
  have hpsd : U.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hU]
    · have := hU0 x
      simpa using this
  have hspec : ∀ t ∈ spectrum ℝ U, 0 ≤ t := fun t ht => by
    open scoped MatrixOrder in
    exact spectrum_nonneg_of_nonneg hpsd.nonneg ht
  set f : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹ with hf
  set g : ℝ → ℝ := fun t => t⁻¹ with hg
  obtain ⟨hPP, hPT⟩ := sp_constProj (l := l)
  -- `W` is symmetric
  refine ⟨?_, ?_⟩
  · have h := (cfc_predicate f U : IsSelfAdjoint (cfc f U))
    change star (cfc f U) = cfc f U at h
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h
  -- `W² = g(U)`
  have hWW : cfc f U * cfc f U = cfc g U := by
    rw [← cfc_mul f f U (hc f) (hc f)]
    refine cfc_congr fun t ht => ?_
    have h0 := hspec t ht
    simp only [hf, hg]
    rw [← mul_inv, Real.mul_self_sqrt h0]
  rw [hWW]
  -- `e(U) = U g(U)`, `U e(U) = U`, `g(U) = g(U)² U`
  have hid : cfc (fun t : ℝ => t) U = U := cfc_id' ℝ U hsa
  have hE : cfc (fun t : ℝ => t * t⁻¹) U = U * cfc g U := by
    rw [cfc_mul (fun t : ℝ => t) g U (hc _) (hc g), hid]
  have hUE : U * cfc (fun t : ℝ => t * t⁻¹) U = U := by
    calc U * cfc (fun t : ℝ => t * t⁻¹) U =
          cfc (fun t : ℝ => t) U * cfc (fun t : ℝ => t * t⁻¹) U := by rw [hid]
      _ = cfc (fun t : ℝ => t * (t * t⁻¹)) U :=
          (cfc_mul (fun t : ℝ => t) (fun t : ℝ => t * t⁻¹) U (hc _) (hc _)).symm
      _ = cfc (fun t : ℝ => t) U := cfc_congr fun t _ => by
          by_cases h : t = 0
          · simp [h]
          · field_simp
      _ = U := hid
  have hG : cfc g U = cfc g U * cfc g U * U := by
    calc cfc g U = cfc (fun t => g t * g t * t) U := cfc_congr fun t _ => by
          simp only [hg]
          by_cases h : t = 0
          · simp [h]
          · field_simp
      _ = cfc (fun t => g t * g t) U * cfc (fun t : ℝ => t) U :=
          cfc_mul (fun t => g t * g t) (fun t : ℝ => t) U (hc _) (hc _)
      _ = cfc g U * cfc g U * U := by rw [cfc_mul g g U (hc g) (hc g), hid]
  have hPU : constProj * U = 0 := by
    have := congrArg Matrix.transpose hUP
    rwa [transpose_mul, hPT, hU, transpose_zero] at this
  have hGP : cfc g U * constProj = 0 := by
    rw [hG, Matrix.mul_assoc, hUP, Matrix.mul_zero]
  have hPE : constProj * cfc (fun t : ℝ => t * t⁻¹) U = 0 := by
    rw [hE, ← Matrix.mul_assoc, hPU, Matrix.zero_mul]
  -- `e(U) + Π₀ᶜ = 1`
  have hU1 : IsUnit (U + constProj) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hEP : cfc (fun t : ℝ => t * t⁻¹) U + constProj = 1 := by
    have h0 : (U + constProj) * (1 - cfc (fun t : ℝ => t * t⁻¹) U - constProj) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, Matrix.add_mul,
        hUE, hPE, hUP, hPP]
      abel
    have h1 := congrArg (fun M => hU1.unit⁻¹.val * M) h0
    simp only [← Matrix.mul_assoc, IsUnit.val_inv_mul, Matrix.one_mul, Matrix.mul_zero] at h1
    rw [sub_sub, sub_eq_zero] at h1
    exact h1.symm
  -- `(g(U) + Π)(U + Π) = 1`
  have hinv : (cfc g U + constProj) * (U + constProj) = 1 := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hGP, hPU, hPP, ← hEP, hE]
    have : cfc g U * U = U * cfc g U := by
      calc cfc g U * U = cfc g U * cfc (fun t : ℝ => t) U := by rw [hid]
        _ = cfc (fun t => g t * t) U := (cfc_mul g (fun t : ℝ => t) U (hc g) (hc _)).symm
        _ = cfc (fun t => t * g t) U := cfc_congr fun t _ => mul_comm _ _
        _ = cfc (fun t : ℝ => t) U * cfc g U := cfc_mul (fun t : ℝ => t) g U (hc _) (hc g)
        _ = U * cfc g U := by rw [hid]
    rw [this]
    abel
  rw [offConstInv, Matrix.inv_eq_left_inv hinv]
  abel

/-! ### Real brackets against `Π₀` give complex brackets -/

/-- The form of `Π₀` is at most the identity form. -/
private theorem sp_offConst_le (f : Site l → ℝ) :
    f ⬝ᵥ ((offConst : Matrix (Site l) (Site l) ℝ) *ᵥ f) ≤ f ⬝ᵥ f := by
  have hP : (constProj : Matrix (Site l) (Site l) ℝ) *ᵥ f =
      fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b := by
    ext a
    simp [constProj, mulVec, dotProduct, Finset.mul_sum]
  rw [offConst, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, hP]
  have e1 : f ⬝ᵥ (fun _ => (Fintype.card (Site l) : ℝ)⁻¹ * ∑ b, f b) =
      (Fintype.card (Site l) : ℝ)⁻¹ * (∑ b, f b) ^ 2 := by
    simp only [dotProduct]
    rw [← Finset.sum_mul]
    ring
  rw [e1]
  have : 0 ≤ (Fintype.card (Site l) : ℝ)⁻¹ * (∑ b, f b) ^ 2 := by positivity
  linarith

/-- For a real symmetric `M`, `∑_p (Mf)_p² = f·M²f`. -/
private theorem sp_sq_form {M : Matrix (Site l) (Site l) ℝ} (hM : Mᵀ = M) (f : Site l → ℝ) :
    ∑ p, (M *ᵥ f) p ^ 2 = f ⬝ᵥ ((M * M) *ᵥ f) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM]
  simp only [dotProduct, sq]

/-- The entries of a real matrix applied to a complex vector: `|(Mw)_p|² = (M Re w)_p² +
(M Im w)_p²`. -/
private theorem sp_real_apply (M : Matrix (Site l) (Site l) ℝ) (w : Site l → ℂ) (p : Site l) :
    ‖((M.map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      (M *ᵥ fun q => (w q).re) p ^ 2 + (M *ᵥ fun q => (w q).im) p ^ 2 := by
  have hre : (((M.map Complex.ofReal) *ᵥ w) p).re = (M *ᵥ fun q => (w q).re) p := by
    simp [mulVec, dotProduct, Complex.re_sum]
  have him : (((M.map Complex.ofReal) *ᵥ w) p).im = (M *ᵥ fun q => (w q).im) p := by
    simp [mulVec, dotProduct, Complex.im_sum]
  rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
  ring

/-- A real bracket `v∑_y B_y² ≼ KΠ₀` of real symmetric `B_y` bounds the complex bracket:
`v∑_y‖B_y w‖² ≤ K‖w‖²`. -/
private theorem sp_realBracket {ι : Type*} [Fintype ι] (BK : ι → Matrix (Site l) (Site l) ℝ)
    (hsym : ∀ y, (BK y)ᵀ = BK y) {v K : ℝ} (hK : 0 ≤ K)
    (h : LoewnerLe (v • ∑ y, BK y * BK y) (K • offConst)) (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖(((BK y).map Complex.ofReal) *ᵥ w) p‖ ^ 2 ≤ K * ∑ p, ‖w p‖ ^ 2 := by
  set a : Site l → ℝ := fun q => (w q).re with ha
  set b : Site l → ℝ := fun q => (w q).im with hb
  have hform : ∀ f : Site l → ℝ, f ⬝ᵥ ((v • ∑ y, BK y * BK y) *ᵥ f) =
      v * ∑ y, ∑ p, (BK y *ᵥ f) p ^ 2 := fun f => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => (sp_sq_form (hsym y) f).symm
  have hKf : ∀ f : Site l → ℝ, f ⬝ᵥ ((K • offConst) *ᵥ f) ≤ K * f ⬝ᵥ f := fun f => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sp_offConst_le f) hK
  have h1 := (h a).trans (hKf a)
  have h2 := (h b).trans (hKf b)
  rw [hform] at h1 h2
  have e : v * ∑ y, ∑ p, ‖(((BK y).map Complex.ofReal) *ᵥ w) p‖ ^ 2 =
      v * (∑ y, ∑ p, (BK y *ᵥ a) p ^ 2) + v * ∑ y, ∑ p, (BK y *ᵥ b) p ^ 2 := by
    simp only [sp_real_apply, Finset.sum_add_distrib, mul_add]
    rfl
  have e2 : ∑ p, ‖w p‖ ^ 2 = a ⬝ᵥ a + b ⬝ᵥ b := by
    simp only [dotProduct, ← Finset.sum_add_distrib, ha, hb]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
  rw [e, e2]
  linarith

/-! ### The coefficient of the normalized inverse is real symmetric -/

/-- The derivative of a real function read in `ℂ` is real. -/
private theorem sp_fderiv_ofReal {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (f : E' → ℝ) (x v : E') :
    fderiv ℝ (fun z => ((f z : ℝ) : ℂ)) x v = ((fderiv ℝ f x v : ℝ) : ℂ) := by
  by_cases hf : DifferentiableAt ℝ f x
  · have h := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    simp only [Function.comp_def, Complex.ofRealCLM_apply] at h
    rw [h]
    rfl
  · have hg : ¬ DifferentiableAt ℝ (fun z => ((f z : ℝ) : ℂ)) x := by
      intro hg
      apply hf
      have := Complex.reCLM.differentiableAt.comp x hg
      simpa [Function.comp_def] using this
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hg]
    simp

/-- The pencil of a state is symmetric. -/
private theorem sp_pencil_symm (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    (fieldPencil (respHam Z) E β ν)ᵀ = fieldPencil (respHam Z) E β ν := by
  have hH : (respHam Z)ᵀ = respHam Z := root_transpose_eq (gen_herm Z) (gen_real Z)
  rw [fieldPencil, transpose_sub, transpose_sub, hH, transpose_smul, transpose_one,
    transpose_smul, diagonal_transpose]

/-- `𝓛` of the data of §13 is symmetric at every state and field. -/
private theorem sp_Lap_symm (E γ Y : ℝ) (p : (Site l → ℝ) × ℝ) (ν : Site l → ℂ) :
    (clData E γ Y p ν).Lapᵀ = (clData E γ Y p ν).Lap := by
  have hG : ∀ a b, (clData E γ Y p ν).G b a = (clData E γ Y p ν).G a b := fun a b => by
    have h := congrArg (fun M => M a b)
      (Matrix.transpose_nonsing_inv (fieldPencil (respHam p.1) E (remVar γ p.2) ν))
    simp only [transpose_apply, sp_pencil_symm] at h
    change ((Y⁻¹ : ℝ) : ℂ) * _ = ((Y⁻¹ : ℝ) : ℂ) * _
    rw [h]
  have hC : ∀ a b, (clData E γ Y p ν).C b a = (clData E γ Y p ν).C a b := fun a b => by
    simp only [RespData.C, of_apply, hG a b]
    ring
  ext a b
  simp only [RespData.Lap, transpose_apply, Matrix.sub_apply, diagonal_apply, of_apply,
    RespData.T0, hC a b, eq_comm (a := b)]
  split_ifs with h
  · rw [h]
  · rfl

/-- `offConstInv` keeps symmetry. -/
private theorem sp_offConstInv_symm {X : Matrix (Site l) (Site l) ℝ} (hX : Xᵀ = X) :
    (offConstInv X)ᵀ = offConstInv X := by
  have hP := (sp_constProj (l := l)).2
  rw [offConstInv, transpose_sub, Matrix.transpose_nonsing_inv, transpose_add, hX, hP]

/-- The stopped coefficient of `𝒦 = 𝓛⁺` is real and symmetric. -/
private theorem sp_K_real {n : ℕ} {Ωs : Fin (n + 1) → Type} (E 𝔪 cg ρ : ℝ) (m : ℂ)
    (g : GridNodes n) (j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs) :
    ((comparisonStep_linProc E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re).map
        Complex.ofReal =
      comparisonStep_linProc E 𝔪 cg ρ m g (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
        j y ω ∧
    ((comparisonStep_linProc E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re)ᵀ =
      (comparisonStep_linProc E 𝔪 cg ρ m g
        (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω).map Complex.re := by
  unfold comparisonStep_linProc
  split_ifs with hgood
  · refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.map_apply, comparisonStep_lin, of_apply, comparisonNode_fn]
      rw [sp_fderiv_ofReal]
      simp
    · ext a b
      simp only [Matrix.map_apply, transpose_apply, comparisonStep_lin, of_apply,
        comparisonNode_fn]
      congr 3
      funext Z
      have h := congrArg (fun M => M a b) (sp_offConstInv_symm (sp_Lap_symm E (1 / 𝔪) m.im
        (Z, gridTime g j) ((contStep E (1 / 𝔪) ρ (Z, gridTime g j)
          ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)))
      simp only [transpose_apply] at h
      rw [h]
  · simp

/-- The derivative of `U F V` for constant `U`, `V` and entrywise differentiable `F`. -/
private theorem sp_fderiv_sandwich {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (U V : Matrix (Site l) (Site l) ℂ) (F : E' → Matrix (Site l) (Site l) ℂ) (x v : E')
    (hF : ∀ a b, DifferentiableAt ℝ (fun z => F z a b) x) :
    (of fun a b => fderiv ℝ (fun z => (U * F z * V) a b) x v) =
      U * (of fun a b => fderiv ℝ (fun z => F z a b) x v) * V := by
  ext a b
  simp only [of_apply, Matrix.mul_apply]
  have h : HasFDerivAt (fun z => ∑ d, (∑ c, U a c * F z c d) * V d b)
      (∑ d, V d b • ∑ c, U a c • fderiv ℝ (fun z => F z c d) x) x :=
    HasFDerivAt.fun_sum fun d _ => (HasFDerivAt.fun_sum fun c _ =>
      (hF c d).hasFDerivAt.const_mul (U a c)).mul_const (V d b)
  rw [h.fderiv]
  simp [mul_comm]

/-! ### Inputs at a state of a branch -/

open Anderson2D.Warm

/-- Weighted Cauchy–Schwarz for complex sums: `|∑ xy|² ≤ (∑|x|²/c)(∑ c|y|²)`. -/
private theorem sp_ccs_w {ι : Type*} (s : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 < c i)
    (x y : ι → ℂ) :
    ‖∑ i ∈ s, x i * y i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖ ^ 2 / c i) * ∑ i ∈ s, c i * ‖y i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, x i * y i‖ ≤ ∑ i ∈ s, ‖x i‖ * ‖y i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖x i‖ / Real.sqrt (c i))
    (fun i => Real.sqrt (c i) * ‖y i‖)
  have e1 : ∀ i, ‖x i‖ / Real.sqrt (c i) * (Real.sqrt (c i) * ‖y i‖) = ‖x i‖ * ‖y i‖ :=
    fun i => by
      have := Real.sqrt_pos.2 (hc i)
      field_simp
  have e2 : ∀ i, (‖x i‖ / Real.sqrt (c i)) ^ 2 = ‖x i‖ ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (Real.sqrt (c i) * ‖y i‖) ^ 2 = c i * ‖y i‖ ^ 2 := fun i => by
    rw [mul_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- From `S² ≤ t S` with `S ≥ 0` and `t ≥ 0`: `S ≤ t`. -/
private theorem sp_sq_le {S t : ℝ} (hS : 0 ≤ S) (ht : 0 ≤ t) (h : S ^ 2 ≤ t * S) : S ≤ t := by
  rcases hS.eq_or_lt with h0 | h0
  · rw [← h0] at h ⊢
    nlinarith
  · nlinarith


/-- `ξ(j)_k = 𝒮_kj/√(𝔪c_j)`. -/
private theorem sp_xi_apply (d : RespData l) (j k : Site l) :
    d.ξ j k = d.S k j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
  simp only [RespData.ξ, RespData.Zdir, mulVec, dotProduct, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The noise `Z` is white with variance `1/𝔪` in `L²(c)`: under `‖𝒮‖_{L²(c)} ≤ C₀`,
`∑ⱼ|∑ₖ ρₖ ξ(j)ₖ|² ≤ C₀²𝔪⁻¹∑ₖ|ρₖ|²/cₖ`. -/
private theorem sp_white (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a) {C₀ : ℝ}
    (hS : L2cLe d.mass d.S C₀) (ρ : Site l → ℂ) :
    ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 ≤ C₀ ^ 2 / d.m * ∑ k, ‖ρ k‖ ^ 2 / d.mass k := by
  set τ : Site l → ℂ := fun j => ∑ k, ρ k * d.S k j with hτ
  set T := ∑ j, ‖τ j‖ ^ 2 / d.mass j with hT
  set R := ∑ k, ‖ρ k‖ ^ 2 / d.mass k with hR
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hc j).le
  have hL : ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 = T / d.m := by
    rw [hT, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : ∑ k, ρ k * d.ξ j k = τ j * ((1 / Real.sqrt (d.m * d.mass j) : ℝ) : ℂ) := by
      rw [hτ, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by rw [sp_xi_apply]; ring
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_pow,
      Real.sq_sqrt (mul_pos hm (hc j)).le]
    field_simp
  set g : Site l → ℂ := fun j => star (τ j) / (d.mass j : ℂ) with hg
  have hgT : ∑ j, d.mass j * ‖g j‖ ^ 2 = T := Finset.sum_congr rfl fun j _ => by
    rw [hg, norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (hc j).le]
    have := (hc j).ne'
    field_simp
  have e : (T : ℂ) = ∑ k, ρ k * (d.S *ᵥ g) k := by
    have e1 : (T : ℂ) = ∑ j, τ j * g j := by
      rw [hT]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hg, Complex.star_def, mul_div_assoc', Complex.mul_conj']
    rw [e1]
    simp only [hτ, mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 : T ^ 2 ≤ R * (C₀ ^ 2 * T) := by
    have := congrArg norm e
    rw [Complex.norm_real, Real.norm_of_nonneg hT0] at this
    rw [show T ^ 2 = ‖∑ k, ρ k * (d.S *ᵥ g) k‖ ^ 2 by rw [← this]]
    calc _ ≤ R * ∑ k, d.mass k * ‖(d.S *ᵥ g) k‖ ^ 2 := sp_ccs_w _ _ hc _ _
      _ ≤ R * (C₀ ^ 2 * T) := by
        rw [← hgT]
        exact mul_le_mul_of_nonneg_left (hS g) hR0
  have h2 : T ≤ C₀ ^ 2 * R := sp_sq_le hT0 (by positivity) (by nlinarith)
  rw [hL, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hm]
  linarith

open Filter Topology

/-- A `C²` function of the state is `C²` in `Z` at fixed `s`. -/
private theorem sp_sZ {F : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (hF : ContDiffAt ℝ 2 F p) : ContDiffAt ℝ 2 (fun Z => F (Z, p.2)) p.1 :=
  hF.comp p.1 (contDiffAt_id.prodMk contDiffAt_const)

/-- The noise commutes with a real-linear map. -/
private theorem sp_nz_clm (γ : ℝ) (L : ℂ →L[ℝ] ℂ) {F : (Site l → ℝ) × ℝ → ℂ}
    {p : (Site l → ℝ) × ℝ} (hF : ContDiffAt ℝ 2 F p) (j : Site l) :
    noiseCoef γ (fun p' => L (F p')) p j = L (noiseCoef γ F p j) := by
  simp only [noiseCoef]
  have hd := (sp_sZ hF).differentiableAt (by norm_num)
  have h := (L.hasFDerivAt.comp p.1 hd.hasFDerivAt).fderiv
  simp only [Function.comp_def] at h
  rw [h, ContinuousLinearMap.comp_apply, ← Complex.real_smul, ← Complex.real_smul, L.map_smul]



omit [NeZero l] in
/-- The noise only depends on the germ at `p`. -/
private theorem sp_nz_congr (γ : ℝ) {F G : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ}
    (h : F =ᶠ[𝓝 p] G) (j : Site l) : noiseCoef γ F p j = noiseCoef γ G p j := by
  have ht : Tendsto (fun Z : Site l → ℝ => (Z, p.2)) (𝓝 p.1) (𝓝 p) := by
    have : Continuous (fun Z : Site l → ℝ => (Z, p.2)) := by fun_prop
    simpa using this.tendsto p.1
  have hZ : (fun Z => F (Z, p.2)) =ᶠ[𝓝 p.1] fun Z => G (Z, p.2) := h.comp_tendsto ht
  simp only [noiseCoef, hZ.fderiv_eq]


/-- The rows of `J₀`: `∑_b |C_ab|⁴/c_b ≤ 𝔪²c_a²J₀` ((5.10)). -/
private theorem sp_Jrow (d : RespData l) (hm : 0 < d.m) (hc : ∀ a, 0 < d.mass a)
    (a : Site l) : ∑ b, ‖d.C a b‖ ^ 4 / d.mass b ≤ d.m ^ 2 * d.mass a ^ 2 * d.J 0 := by
  have hterm : ∀ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 =
      ‖d.C a b‖ ^ 4 / d.mass b / (d.m ^ 2 * d.mass a ^ 2) := fun b => by
    have := (hc a).ne'
    have := (hc b).ne'
    have := hm.ne'
    rw [RespData.D, mul_zero, pow_zero, mul_one]
    field_simp
  have hJ : ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2 ≤ d.J 0 :=
    le_ciSup (f := fun a => ∑ b, d.mass b * d.rho a b ^ (2 * 0) * d.D a b ^ 2)
      (Set.finite_range _).bddAbove a
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.sum_div] at hJ
  have hpos : 0 < d.m ^ 2 * d.mass a ^ 2 := by
    have := hc a
    positivity
  rw [div_le_iff₀ hpos] at hJ
  linarith

omit [NeZero l] in
/-- The scaled pencil: `fieldPencil (YH) (YE) (Y²β) (ν/Y) = Y·fieldPencil H E β ν`. -/
private theorem sp_pencil (Y E β : ℝ) (hY : Y ≠ 0) (R : Matrix (Site l) (Site l) ℂ)
    (ν : Site l → ℂ) :
    fieldPencil ((Y : ℂ) • R) (Y * E) (Y ^ 2 * β) (fun x => ν x / (Y : ℂ)) =
      (Y : ℂ) • fieldPencil R E β ν := by
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY
  ext x z
  by_cases h : x = z
  · subst h
    simp only [fieldPencil, Matrix.sub_apply, Matrix.smul_apply, one_apply_eq, diagonal_apply_eq,
      smul_eq_mul]
    push_cast
    field_simp
  · simp [fieldPencil, h]

/-- At a state of a branch, the §13 data are those of a positive root of `YH`, `YE`. -/
private theorem sp_root {E γ Y : ℝ} (hY : 0 < Y) {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p' : (Site l → ℝ) × ℝ}
    (hp' : p' ∈ U) :
    ((Y : ℂ) • respHam p'.1).IsHermitian ∧ (∀ x z, (((Y : ℂ) • respHam p'.1) x z).im = 0) ∧
      IsPositiveRoot ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
        (branchCl E γ Y ν p').ν ∧
      (branchCl E γ Y ν p').G = (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E)
        (branchCl E γ Y ν p').β (branchCl E γ Y ν p').ν)⁻¹ := by
  obtain ⟨hdet, hdiag, him⟩ := hν.2.2 p' hp'
  have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY.ne'
  have hP : fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν = (Y : ℂ) • fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p') :=
    sp_pencil Y E _ hY.ne' _ _
  have hinv : (fieldPencil ((Y : ℂ) • respHam p'.1) (Y * E) (branchCl E γ Y ν p').β
      (branchCl E γ Y ν p').ν)⁻¹ = (branchCl E γ Y ν p').G := by
    rw [hP]
    apply Matrix.inv_eq_right_inv
    change _ * (((Y⁻¹ : ℝ) : ℂ) • _) = 1
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_nonsing_inv _ hdet]
    push_cast
    rw [mul_inv_cancel₀ hY', one_smul]
  refine ⟨(gen_herm _).smul (Complex.conj_ofReal Y), fun x z => ?_, ⟨?_, fun x => ?_, fun x => ?_⟩,
    hinv.symm⟩
  · simp [Complex.mul_im, gen_real p'.1 x z]
  · rw [hP, det_smul]
    exact (IsUnit.pow _ (Ne.isUnit hY')).mul hdet
  · rw [hinv]
    change ν p' x / (Y : ℂ) = (((Y⁻¹ : ℝ) : ℂ) • (fieldPencil (respHam p'.1) E (remVar γ p'.2)
      (ν p'))⁻¹) x x
    rw [Matrix.smul_apply, ← hdiag x, smul_eq_mul]
    push_cast
    field_simp
  · change 0 < (ν p' x / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos (him x) hY

/-- The data of §13 and of the branch at a state agree in `C`, `𝒬` and `𝔪c`; `y` and `c`
scale by `Y`. -/
private theorem sp_units0 {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').C = (branchData (1 / γ) E γ ν p').C ∧
      (branchCl E γ Y ν p').Qd = (branchData (1 / γ) E γ ν p').Qd ∧
      (∀ a, (branchCl E γ Y ν p').m * (branchCl E γ Y ν p').mass a =
        (branchData (1 / γ) E γ ν p').m * (branchData (1 / γ) E γ ν p').mass a) ∧
      (∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y) ∧
      (∀ a, (branchCl E γ Y ν p').mass a = Y * (branchData (1 / γ) E γ ν p').mass a) := by
  have hY0 : Y ≠ 0 := hY.ne'
  have hγ0 : γ ≠ 0 := hγ.ne'
  have hy : ∀ a, (branchCl E γ Y ν p').y a = (branchData (1 / γ) E γ ν p').y a / Y := fun a => by
    simp only [RespData.y, branchCl, clData, branchData, Complex.div_ofReal_im]
  have hs : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY.le
  have hs0 : Real.sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY).ne'
  refine ⟨?_, ?_, fun a => ?_, hy, fun a => ?_⟩
  · ext a b
    simp only [RespData.C, of_apply, hy, Real.sqrt_div' _ hY.le]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    push_cast
    have hs' : (Real.sqrt Y : ℂ) ^ 2 = (Y : ℂ) := by
      rw [sq, ← Complex.ofReal_mul, hs]
    have hs0' : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs0
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    field_simp
    rw [hs']
    ring
  · ext a b
    simp only [RespData.Qd, of_apply, hy]
    simp only [branchCl, clData, branchData, Matrix.smul_apply, smul_eq_mul, RespData.y]
    rw [div_div_div_cancel_right₀ hY0]
    have hY' : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hY0
    push_cast
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp
  · simp only [RespData.mass, RespData.h, hy]
    simp only [branchCl, clData, branchData, RespData.y]
    field_simp

/-- The noise, drift and coefficient data of (5.12) are unit free. -/
private theorem sp_units {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    (ν : (Site l → ℝ) × ℝ → Site l → ℂ) (p' : (Site l → ℝ) × ℝ) :
    (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir ∧
      (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S ∧
      (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u ∧
      (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ ∧
      (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi ∧
      (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B ∧
      (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v ∧
      (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
  obtain ⟨hC, hQ, hM, -, -⟩ := sp_units0 (E := E) hγ hY ν p'
  have hZ : (branchCl E γ Y ν p').Zdir = (branchData (1 / γ) E γ ν p').Zdir := by
    funext j a
    simp only [RespData.Zdir, hM]
  have hS : (branchCl E γ Y ν p').S = (branchData (1 / γ) E γ ν p').S := by
    simp only [RespData.S, hQ]
  have hu : (branchCl E γ Y ν p').u = (branchData (1 / γ) E γ ν p').u := by
    funext j
    simp only [RespData.u, hS, hQ, hZ]
  have hξ : (branchCl E γ Y ν p').ξ = (branchData (1 / γ) E γ ν p').ξ := by
    funext j
    simp only [RespData.ξ, hS, hZ]
  have hN : (branchCl E γ Y ν p').Nxi = (branchData (1 / γ) E γ ν p').Nxi := by
    funext j
    simp only [RespData.Nxi, hC, hξ]
  have hB : (branchCl E γ Y ν p').B = (branchData (1 / γ) E γ ν p').B := by
    simp only [RespData.B, hu, hC, hZ]
  have hv : (branchCl E γ Y ν p').v = (branchData (1 / γ) E γ ν p').v := by
    have hg : (branchCl E γ Y ν p').gd = (branchData (1 / γ) E γ ν p').gd := by
      funext a
      simp only [RespData.gd, hC, hB, hM]
    simp only [RespData.v, hS, hg]
  have hV : (branchCl E γ Y ν p').Vc = (branchData (1 / γ) E γ ν p').Vc := by
    simp only [RespData.Vc, hv, hB]
  exact ⟨hZ, hS, hu, hξ, hN, hB, hv, hV⟩

/-! ### Smoothness along a branch -/

section Smooth

attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- The pencil of a state is the hopping part plus a diagonal. -/
private theorem sp_pencil0 (Z : Site l → ℝ) (E β : ℝ) (ν : Site l → ℂ) :
    fieldPencil (respHam Z) E β ν = (hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)) +
      diagonal (fun x => ((Z x : ℝ) : ℂ) - (β : ℂ) * ν x) := by
  ext x z
  by_cases h : x = z
  · subst h
    simp [fieldPencil, respHam]
    ring
  · simp [fieldPencil, respHam, h, one_apply_ne h]

/-- The entries of a branch are `C²` at a state of `U`. -/
private theorem sp_nu_smooth {E γ : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) {p : (Site l → ℝ) × ℝ} (hp : p ∈ U)
    (x : Site l) : ContDiffAt ℝ 2 (fun p' => ν p' x) p :=
  (contDiffAt_pi.1 (hν.2.1.contDiffAt (hν.1.mem_nhds hp)) x).of_le (by norm_num)

/-- The entries of the resolvent of a branch are `C²` at a state of `U`. -/
private theorem sp_G_smooth {E γ : ℝ} {p : (Site l → ℝ) × ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U) (hp : p ∈ U) (a b : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchData (1 / γ) E γ ν p').G a b) p := by
  set D : (Site l → ℂ) →L[ℝ] Matrix (Site l) (Site l) ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Site l) ℝ ℂ)
  set A := hopping l - (E : ℂ) • (1 : Matrix (Site l) (Site l) ℂ)
  set w : (Site l → ℝ) × ℝ → Site l → ℂ := fun p' x => ((p'.1 x : ℝ) : ℂ) -
    (remVar γ p'.2 : ℂ) * ν p' x with hw
  have hν' : ContDiffAt ℝ 2 ν p := (hν.2.1.contDiffAt (hν.1.mem_nhds hp)).of_le (by norm_num)
  have hwc : ContDiffAt ℝ 2 w p := by
    refine contDiffAt_pi' fun x => ?_
    have h0 : ContDiff ℝ 2 (fun p' : (Site l → ℝ) × ℝ => p'.1 x) := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((p'.1 x : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp h0).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
      (Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt
    exact h1.sub (h2.mul (contDiffAt_pi.1 hν' x))
  have hK : ContDiffAt ℝ 2 (fun p' => A + D (w p')) p :=
    contDiffAt_const.add (D.contDiff.contDiffAt.comp p hwc)
  have hU : IsUnit (A + D (w p)) := by
    have := (hν.2.2 p hp).1
    rw [sp_pencil0] at this
    exact (Matrix.isUnit_iff_isUnit_det _).mpr this
  have hinv : ContDiffAt ℝ 2 Ring.inverse (A + D (w p)) := by
    have := contDiffAt_ringInverse ℝ (n := 2) hU.unit
    rwa [hU.unit_spec] at this
  have hc :=
    (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)).contDiff.contDiffAt.comp
      p (hinv.comp p hK)
  have hfun : (fun p' => (branchData (1 / γ) E γ ν p').G a b) =
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ a b)) ∘
        (Ring.inverse ∘ fun p' => A + D (w p')) := by
    funext p'
    rw [Function.comp_apply, Function.comp_apply]
    change (fieldPencil (respHam p'.1) E (remVar γ p'.2) (ν p'))⁻¹ a b = _
    rw [sp_pencil0]
    simp [D, w, A, nonsing_inv_eq_ringInverse]
  rw [hfun]
  exact hc

end Smooth

omit [NeZero l] in
/-- The square root is `C²` at a positive point. -/
private theorem sp_sqrt_smooth {x : ℝ} (hx : 0 < x) : ContDiffAt ℝ 2 Real.sqrt x := by
  have h : ContDiffAt ℝ 2 (fun y => Real.exp (Real.log y / 2)) x :=
    Real.contDiff_exp.contDiffAt.comp x ((Real.contDiffAt_log.2 hx.ne').div_const 2)
  refine h.congr_of_eventuallyEq ((lt_mem_nhds hx).mono fun y hy => ?_)
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- `remVar γ s` as a complex function of the state is `C²`. -/
private theorem sp_rv_smooth (γ : ℝ) (p : (Site l → ℝ) × ℝ) :
    ContDiffAt ℝ 2 (fun p' : (Site l → ℝ) × ℝ => ((remVar γ p'.2 : ℝ) : ℂ)) p :=
  (Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul (Real.contDiff_exp.comp contDiff_snd.neg))).contDiffAt

/-- The §13 data along a branch are `C²` at a state of `U`: `C_ab`, `G_ab`, `y_a` and `β`. -/
private theorem sp_smooth {E γ Y : ℝ} (hγ : 0 < γ) (hY : 0 < Y)
    {ν : (Site l → ℝ) × ℝ → Site l → ℂ} {U : Set ((Site l → ℝ) × ℝ)} (hν : IsBranch E γ ν U)
    {p : (Site l → ℝ) × ℝ} (hp : p ∈ U) :
    (∀ a b, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').C a b) p) ∧
      (∀ a b, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').G a b) p) ∧
      (∀ a, ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').y a : ℝ) : ℂ)) p) ∧
      ContDiffAt ℝ 2 (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p := by
  have hy := (hν.2.2 p hp).2.2
  have hSs : ∀ x, ContDiffAt ℝ 2 (fun p' => ((Real.sqrt (ν p' x).im : ℝ) : ℂ)) p :=
    fun x => Complex.ofRealCLM.contDiff.contDiffAt.comp p
      ((sp_sqrt_smooth (hy x)).comp p
        (Complex.imCLM.contDiff.contDiffAt.comp p (sp_nu_smooth hν hp x)))
  refine ⟨fun a b => ?_, fun a b => ?_, fun a => ?_, ?_⟩
  · have hfun : (fun p' => (branchCl E γ Y ν p').C a b) = fun p' =>
        ((remVar γ p'.2 : ℝ) : ℂ) * ((Real.sqrt (ν p' a).im : ℝ) : ℂ) *
          (branchData (1 / γ) E γ ν p').G a b * ((Real.sqrt (ν p' b).im : ℝ) : ℂ) := by
      funext p'
      rw [(sp_units0 hγ hY ν p').1]
      rfl
    rw [hfun]
    exact (((sp_rv_smooth γ p).mul (hSs a)).mul (sp_G_smooth hν hp a b)).mul (hSs b)
  · have hfun : (fun p' => (branchCl E γ Y ν p').G a b) = fun p' =>
        ((Y⁻¹ : ℝ) : ℂ) * (branchData (1 / γ) E γ ν p').G a b := rfl
    rw [hfun]
    exact contDiffAt_const.mul (sp_G_smooth hν hp a b)
  · have hfun : (fun p' => (((branchCl E γ Y ν p').y a : ℝ) : ℂ)) = fun p' =>
        Complex.ofRealCLM (Complex.imCLM (((Y⁻¹ : ℝ) : ℂ) * ν p' a)) := by
      funext p'
      simp only [RespData.y, branchCl, clData, Complex.ofRealCLM_apply, Complex.imCLM_apply]
      congr 1
      rw [div_eq_inv_mul, Complex.ofReal_inv]
    rw [hfun]
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp p (Complex.imCLM.contDiff.contDiffAt.comp p
      (contDiffAt_const.mul (sp_nu_smooth hν hp a)))
  · have hfun : (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
        ((Y ^ 2 : ℝ) : ℂ) * ((remVar γ p'.2 : ℝ) : ℂ) := by
      funext p'
      simp only [branchCl, clData]
      push_cast
      ring
    rw [hfun]
    exact contDiffAt_const.mul (sp_rv_smooth γ p)

private theorem sp_w4 {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a) (w : Site l → ℂ) :
    wNorm 4 c w ^ 4 = ∑ a, ‖w a‖ ^ 4 / c a := by
  have e : wNorm 4 c w = (∑ a, ‖w a‖ ^ 4 / c a) ^ (1 / 4 : ℝ) := by
    rw [wNorm]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [show (1 - 4 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_ofNat, inv_mul_eq_div]
  have hS : 0 ≤ ∑ a, ‖w a‖ ^ 4 / c a :=
    Finset.sum_nonneg fun a _ => div_nonneg (by positivity) (hc a)
  rw [e, ← Real.rpow_mul_natCast hS]
  norm_num

/-- `‖x‖_{2,c} = (∑ |x|²)^{1/2}`. -/
private theorem sp_w2 (c : Site l → ℝ) (x : Site l → ℂ) :
    wNorm 2 c x = Real.sqrt (∑ a, ‖x a‖ ^ 2) := by
  rw [wNorm, Real.sqrt_eq_rpow]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [show (1 - 2 / 2 : ℝ) = 0 by norm_num, Real.rpow_zero, one_mul, Real.rpow_ofNat]

/-- (13.2) in the units of §13 at a state of `BranchState`: the noise of `y_a`, `β` and `C_ab`. -/
private theorem sp_resp {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (j x z : Site l) :
    noiseCoef γ (fun p' => (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) p j =
        (((branchCl E γ Y ν p).y x * ((branchCl E γ Y ν p).u j x).im : ℝ) : ℂ) ∧
      noiseCoef γ (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) p j = 0 ∧
      noiseCoef γ (fun p' => (branchCl E γ Y ν p').C x z) p j =
        (branchCl E γ Y ν p).Nxi j x z + ((((branchCl E γ Y ν p).u j x).im +
          ((branchCl E γ Y ν p).u j z).im) / 2 : ℝ) * (branchCl E γ Y ν p).C x z := by
  obtain ⟨hγ, hY, -, hν, hp, hinv, -⟩ := hst
  obtain ⟨hC, hQ, -, hy, -⟩ := sp_units0 (E := E) hγ hY ν p
  obtain ⟨-, -, hu, -, hN, -, -, -⟩ := sp_units (E := E) hγ hY ν p
  have hinv' : IsUnit (1 - (branchData (1 / γ) E γ ν p).Qd).det := by
    rw [← hQ]
    exact hinv.1
  have R := branch_response hγ hν hp hinv' j x z
  have hνs := sp_nu_smooth hν hp x
  set L : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp (Y⁻¹ • Complex.imCLM) with hL
  have hLz : ∀ w : ℂ, L w = ((Y⁻¹ * w.im : ℝ) : ℂ) := fun w => by
    simp [hL]
  have hyfun : (fun p' => (((branchCl E γ Y ν p').y x : ℝ) : ℂ)) = fun p' => L (ν p' x) := by
    funext p'
    rw [hLz]
    simp only [RespData.y, branchCl, clData, Complex.div_ofReal_im]
    rw [div_eq_inv_mul]
  have hyx : (branchCl E γ Y ν p).y x = (branchData (1 / γ) E γ ν p).y x / Y := hy x
  have hY0 : Y ≠ 0 := hY.ne'
  have hβfun : (fun p' => (((branchCl E γ Y ν p').β : ℝ) : ℂ)) = fun p' =>
      ((Y ^ 2 * remVar γ p'.2 : ℝ) : ℂ) := rfl
  have hCfun : (fun p' => (branchCl E γ Y ν p').C x z) = fun p' =>
      (branchData (1 / γ) E γ ν p').C x z := by
    funext p'
    rw [(sp_units0 hγ hY ν p').1]
  refine ⟨?_, ?_, ?_⟩
  · rw [hyfun, sp_nz_clm γ L hνs, R.1, hLz, hyx, hu]
    congr 1
    rw [Complex.im_ofReal_mul]
    field_simp
  · rw [hβfun]
    simp [noiseCoef]
  · rw [hCfun, R.2.2.1, hC, hu, hN]

/-- The entries of `𝒬` along a branch are `C²`, and their noise at a state of `BranchState` is
`𝔪c_a·d𝒬_ab = 2C_ab N_ab + C_ab²(Im u_b − Im u_a)`, from (13.2) and `𝒬_ab𝔪c_a = C_ab²`
(§13.9, the analytic powers of (14.6) [wa:triangular]). -/
private theorem sp_Qd_noise {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) (x z : Site l) :
    ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').Qd x z) p ∧
    ∀ j, noiseCoef γ (fun p' => (branchCl E γ Y ν p').Qd x z) p j *
        (((branchCl E γ Y ν p).m * (branchCl E γ Y ν p).mass x : ℝ) : ℂ) =
      2 * (branchCl E γ Y ν p).C x z * (branchCl E γ Y ν p).Nxi j x z +
        (branchCl E γ Y ν p).C x z ^ 2 *
          ((((branchCl E γ Y ν p).u j z).im - ((branchCl E γ Y ν p).u j x).im : ℝ) : ℂ) := by
  obtain ⟨hγ, hY, -, hν, hp, -, -⟩ := id hst
  obtain ⟨-, hGs, hys, hβs⟩ := sp_smooth (E := E) hγ hY hν hp
  have hypos : ∀ p' ∈ U, ∀ w, 0 < (branchCl E γ Y ν p').y w := fun p' hp' w => by
    change 0 < (ν p' w / (Y : ℂ)).im
    rw [Complex.div_ofReal_im]
    exact div_pos ((hν.2.2 p' hp').2.2 w) hY
  -- the real coordinates `y` are `C²`
  have hyr : ∀ w, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').y w) p := fun w => by
    have h := Complex.imCLM.contDiff.contDiffAt.comp p (sp_nu_smooth hν hp w)
    have e : (fun p' => (branchCl E γ Y ν p').y w) = fun p' => (ν p' w).im / Y := by
      funext p'
      simp only [RespData.y, branchCl, clData, Complex.div_ofReal_im]
    rw [e]
    exact h.div_const Y
  have hQs : ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').Qd x z) p := by
    have hr : ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').y z / (branchCl E γ Y ν p').y x) p :=
      (hyr z).div (hyr x) (hypos p hp x).ne'
    have hrc := Complex.ofRealCLM.contDiff.contDiffAt.comp p hr
    have e : (fun p' => (branchCl E γ Y ν p').Qd x z) = fun p' =>
        (((branchCl E γ Y ν p').β : ℝ) : ℂ) * (branchCl E γ Y ν p').G x z ^ 2 *
          Complex.ofRealCLM ((branchCl E γ Y ν p').y z / (branchCl E γ Y ν p').y x) := rfl
    rw [e]
    exact (hβs.mul ((hGs x z).pow 2)).mul hrc
  refine ⟨hQs, fun j => ?_⟩
  obtain ⟨R1, R2, R3⟩ := sp_resp hst j x z
  set d := branchCl E γ Y ν p with hd
  -- the identity `𝒬_xz · βy_x² = C_xz²` near `p`
  have hid : ∀ p' ∈ U, (branchCl E γ Y ν p').Qd x z * ((((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      ((((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y x : ℝ) : ℂ))) =
      (branchCl E γ Y ν p').C x z * (branchCl E γ Y ν p').C x z := fun p' hp' => by
    set e := branchCl E γ Y ν p'
    have hx0 := hypos p' hp' x
    have hz0 := hypos p' hp' z
    have hx : ((Real.sqrt (e.y x) : ℝ) : ℂ) * ((Real.sqrt (e.y x) : ℝ) : ℂ) =
        ((e.y x : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx0.le]
    have hz : ((Real.sqrt (e.y z) : ℝ) : ℂ) * ((Real.sqrt (e.y z) : ℝ) : ℂ) =
        ((e.y z : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hz0.le]
    have hdiv : ((e.y z / e.y x : ℝ) : ℂ) * (((e.y x : ℝ) : ℂ) * ((e.y x : ℝ) : ℂ)) =
        ((e.y z : ℝ) : ℂ) * ((e.y x : ℝ) : ℂ) := by
      have : ((e.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0.ne'
      push_cast
      field_simp
    simp only [RespData.Qd, RespData.C, of_apply]
    linear_combination ((e.β : ℂ) ^ 2 * e.G x z ^ 2) * hdiv +
      (-((e.β : ℂ) ^ 2 * e.G x z ^ 2 * ((e.y z : ℝ) : ℂ))) * hx +
      (-((e.β : ℂ) ^ 2 * e.G x z ^ 2 * ((Real.sqrt (e.y x) : ℝ) : ℂ) *
        ((Real.sqrt (e.y x) : ℝ) : ℂ))) * hz
  have hloc : (fun p' => (branchCl E γ Y ν p').Qd x z * ((((branchCl E γ Y ν p').β : ℝ) : ℂ) *
      ((((branchCl E γ Y ν p').y x : ℝ) : ℂ) * (((branchCl E γ Y ν p').y x : ℝ) : ℂ)))) =ᶠ[𝓝 p]
      fun p' => (branchCl E γ Y ν p').C x z * (branchCl E γ Y ν p').C x z :=
    Filter.eventually_of_mem (hν.1.mem_nhds hp) hid
  have hCs := (sp_smooth (E := E) hγ hY hν hp).1 x z
  have hyy := (gen_prod_rule hγ (hys x) (hys x)).1 j
  have hBs := hβs.mul ((hys x).mul (hys x))
  have hB := (gen_prod_rule hγ hβs ((hys x).mul (hys x))).1 j
  have h1 := (gen_prod_rule hγ hQs hBs).1 j
  have h2 := (gen_prod_rule hγ hCs hCs).1 j
  have hc := sp_nz_congr γ hloc j
  rw [h1, h2, hB, hyy, R1, R2, R3] at hc
  have e0 := hid p hp
  have hmass : (((d.m * d.mass x : ℝ)) : ℂ) = ((d.β : ℝ) : ℂ) * (((d.y x : ℝ) : ℂ) *
      ((d.y x : ℝ) : ℂ)) := by
    have hm0 : d.m ≠ 0 := by
      change 1 / (γ * Y) ≠ 0
      positivity
    have hm0' : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm0
    simp only [RespData.mass, RespData.h]
    push_cast
    field_simp
  rw [hmass]
  push_cast at hc ⊢
  linear_combination hc - 2 * (((d.u j x).im : ℝ) : ℂ) * e0

/-! ### The row bound for the noise of `𝒬` -/

/-- `ε·ε^{1/3} = (ε^{2/3})²`. -/
private theorem sp_eps {ε : ℝ} (hε : 0 ≤ ε) : ε * ε ^ (1 / 3 : ℝ) = (ε ^ (2 / 3 : ℝ)) ^ 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hε]
  calc ε * ε ^ (1 / 3 : ℝ) = ε ^ (1 : ℝ) * ε ^ (1 / 3 : ℝ) := by rw [Real.rpow_one]
    _ = ε ^ ((1 : ℝ) + 1 / 3) := (Real.rpow_add' hε (by norm_num)).symm
    _ = _ := by norm_num

omit [NeZero l] in
/-- `(∑ ab/c)² ≤ (∑ a²/c)(∑ b²/c)`. -/
private theorem sp_cs_c {ι : Type*} (s : Finset ι) (a b c : ι → ℝ) (hc : ∀ i, 0 < c i) :
    (∑ i ∈ s, a i * b i / c i) ^ 2 ≤ (∑ i ∈ s, a i ^ 2 / c i) * ∑ i ∈ s, b i ^ 2 / c i := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => a i / Real.sqrt (c i))
    (fun i => b i / Real.sqrt (c i))
  have e1 : ∀ i, a i / Real.sqrt (c i) * (b i / Real.sqrt (c i)) = a i * b i / c i := fun i => by
    rw [div_mul_div_comm, Real.mul_self_sqrt (hc i).le]
  have e2 : ∀ i, (a i / Real.sqrt (c i)) ^ 2 = a i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  have e3 : ∀ i, (b i / Real.sqrt (c i)) ^ 2 = b i ^ 2 / c i := fun i => by
    rw [div_pow, Real.sq_sqrt (hc i).le]
  simp only [e1, e2, e3] at h
  exact h


/-- `𝒬_xz·𝔪c_x = C_xz²` for data with `𝔪 ≠ 0` and `y > 0`. -/
private theorem sp_Qd_eq (d : RespData l) (hm : d.m ≠ 0) (hy : ∀ w, 0 < d.y w) (x z : Site l) :
    d.Qd x z * ((d.m * d.mass x : ℝ) : ℂ) = d.C x z ^ 2 := by
  have hx : ((Real.sqrt (d.y x) : ℝ) : ℂ) * ((Real.sqrt (d.y x) : ℝ) : ℂ) = ((d.y x : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy x).le]
  have hz : ((Real.sqrt (d.y z) : ℝ) : ℂ) * ((Real.sqrt (d.y z) : ℝ) : ℂ) = ((d.y z : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hy z).le]
  have hmass : (((d.m * d.mass x : ℝ)) : ℂ) = ((d.β : ℝ) : ℂ) * (((d.y x : ℝ) : ℂ) *
      ((d.y x : ℝ) : ℂ)) := by
    have hm0' : (d.m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm
    simp only [RespData.mass, RespData.h]
    push_cast
    field_simp
  have hdiv : ((d.y z / d.y x : ℝ) : ℂ) * (((d.y x : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ)) =
      ((d.y z : ℝ) : ℂ) * ((d.y x : ℝ) : ℂ) := by
    have : ((d.y x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hy x).ne'
    push_cast
    field_simp
  rw [hmass]
  simp only [RespData.Qd, RespData.C, of_apply]
  linear_combination ((d.β : ℂ) ^ 2 * d.G x z ^ 2) * hdiv +
    (-((d.β : ℂ) ^ 2 * d.G x z ^ 2 * ((d.y z : ℝ) : ℂ))) * hx +
    (-((d.β : ℂ) ^ 2 * d.G x z ^ 2 * ((Real.sqrt (d.y x) : ℝ) : ℂ) *
      ((Real.sqrt (d.y x) : ℝ) : ℂ))) * hz

/-- The row bound for the noise of `𝒬` (§13.9, the analytic powers of (14.6) [wa:triangular]): if
`N_jz𝔪c_x = 2C_xz N(j)_xz + C_xz²(Im u(j)_z − Im u(j)_x)` then, for `‖f‖_∞ ≤ 1`,
`∑_j|∑_z N_jz f_z|² ≤ (16C₀² + 8C_W)(ε^{2/3} + ε)`, from the white noise of `𝒮Z`, the rows of
`J₀`, the first clause of (13.8) [cl:mixed], the Ward identity and `∑_j|u(j)_x|² ≤ C_Wε`. -/
private theorem sp_row_core (d : RespData l) {C₀ CW : ℝ} (hm : 0 < d.m) (hc : ∀ x, 0 < d.mass x)
    (hrow : ∀ x, ∑ z, ‖d.C x z‖ ^ 2 = d.m * d.mass x) (hS : L2cLe d.mass d.S C₀)
    (hCW : 0 ≤ CW) (hu : ∀ x, ∑ j, ‖d.u j x‖ ^ 2 ≤ CW * (d.J 0 / d.m))
    (hM4 : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2)
    (hJ : ∀ x, ∑ z, ‖d.C x z‖ ^ 4 / d.mass z ≤ d.m ^ 2 * d.mass x ^ 2 * d.J 0)
    (hε : 0 ≤ d.J 0 / d.m) (x : Site l) (N : Site l → Site l → ℂ)
    (hN : ∀ j z, N j z * ((d.m * d.mass x : ℝ) : ℂ) = 2 * d.C x z * d.Nxi j x z +
      d.C x z ^ 2 * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ))
    (f : Site l → ℂ) (hf : ∀ z, ‖f z‖ ≤ 1) :
    ∑ j, ‖∑ z, N j z * f z‖ ^ 2 ≤
      (16 * C₀ ^ 2 + 8 * CW) * ((d.J 0 / d.m) ^ (2 / 3 : ℝ) + d.J 0 / d.m) := by
  set ε := d.J 0 / d.m with hεdef
  set M := d.m * d.mass x with hMdef
  have hM : 0 < M := mul_pos hm (hc x)
  have hM' : ((M : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hM.ne'
  have hJ0 : d.J 0 = d.m * ε := by
    rw [hεdef]
    field_simp
  -- the two parts of the row
  set g : Site l → ℂ := fun z => d.C x z * f z with hg
  set ρ : Site l → ℂ := fun k => d.C x k * (d.C *ᵥ g) k with hρ
  set A : Site l → ℂ := fun j => -(2 * ∑ k, ρ k * d.ξ j k) with hA
  set B : Site l → ℂ := fun j => ∑ z, d.C x z ^ 2 *
    (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z with hB
  have hsplit : ∀ j, ∑ z, N j z * f z = (A j + B j) / ((M : ℝ) : ℂ) := fun j => by
    rw [eq_div_iff hM', Finset.sum_mul]
    have e : ∀ z, N j z * f z * ((M : ℝ) : ℂ) = 2 * d.C x z * d.Nxi j x z * f z +
        d.C x z ^ 2 * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z := fun z => by
      rw [mul_right_comm, hN j z]
      ring
    rw [Finset.sum_congr rfl fun z _ => e z, Finset.sum_add_distrib]
    congr 1
    have hNxi : ∀ z, d.Nxi j x z = -∑ k, d.C x k * d.ξ j k * d.C k z := fun z => by
      rw [RespData.Nxi, Matrix.neg_apply, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal]
    have e1 : ∀ z, 2 * d.C x z * d.Nxi j x z * f z =
        ∑ k, -(2 * (d.C x k * d.ξ j k) * (d.C k z * (d.C x z * f z))) := fun z => by
      rw [hNxi, Finset.sum_neg_distrib]
      simp only [mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl fun z _ => e1 z, Finset.sum_comm]
    simp only [hA, hρ, hg, mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring
  -- the white part
  have hg2 : ∑ z, ‖g z‖ ^ 2 ≤ M := by
    rw [hMdef, ← hrow x]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [hg, norm_mul, mul_pow]
    have := pow_le_pow_left₀ (norm_nonneg _) (hf z) 2
    rw [one_pow] at this
    exact mul_le_of_le_one_right (sq_nonneg _) this
  have hR : ∑ k, ‖ρ k‖ ^ 2 / d.mass k ≤ 2 * d.m * M ^ 2 * ε ^ (2 / 3 : ℝ) := by
    set R := ∑ k, ‖ρ k‖ ^ 2 / d.mass k with hRdef
    have hR0 : 0 ≤ R := Finset.sum_nonneg fun k _ => div_nonneg (sq_nonneg _) (hc k).le
    have e : R = ∑ k, ‖d.C x k‖ ^ 2 * ‖(d.C *ᵥ g) k‖ ^ 2 / d.mass k :=
      Finset.sum_congr rfl fun k _ => by rw [hρ, norm_mul, mul_pow]
    have hcs := sp_cs_c Finset.univ (fun k => ‖d.C x k‖ ^ 2) (fun k => ‖(d.C *ᵥ g) k‖ ^ 2)
      d.mass hc
    simp only [← pow_mul] at hcs
    rw [← e] at hcs
    have h4 := hM4 g
    have hg4 : (∑ k, ‖g k‖ ^ 2) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun k _ => sq_nonneg _) hg2 2
    have hr1 : 0 ≤ ε ^ (1 / 3 : ℝ) := Real.rpow_nonneg hε _
    have hA0 : 0 ≤ ∑ k, ‖d.C x k‖ ^ 4 / d.mass k :=
      Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
    have hB0 : 0 ≤ ∑ k, ‖(d.C *ᵥ g) k‖ ^ 4 / d.mass k :=
      Finset.sum_nonneg fun k _ => div_nonneg (by positivity) (hc k).le
    have h1 : R ^ 2 ≤ (d.m ^ 2 * d.mass x ^ 2 * d.J 0) *
        (2 * d.m * ε ^ (1 / 3 : ℝ) * M ^ 2) := by
      refine hcs.trans (mul_le_mul (hJ x) (h4.trans ?_) hB0 (by
        have := hc x
        rw [hJ0]
        positivity))
      exact mul_le_mul_of_nonneg_left hg4 (by positivity)
    have h2 : (d.m ^ 2 * d.mass x ^ 2 * d.J 0) * (2 * d.m * ε ^ (1 / 3 : ℝ) * M ^ 2) =
        2 * (d.m * M ^ 2 * ε ^ (2 / 3 : ℝ)) ^ 2 := by
      rw [hJ0, hMdef]
      rw [show (d.m ^ 2 * d.mass x ^ 2 * (d.m * ε)) * (2 * d.m * ε ^ (1 / 3 : ℝ) *
        (d.m * d.mass x) ^ 2) = 2 * (d.m ^ 3 * d.mass x ^ 2) ^ 2 * (ε * ε ^ (1 / 3 : ℝ)) by ring,
        sp_eps hε]
      ring
    have h3 : R ^ 2 ≤ (2 * d.m * M ^ 2 * ε ^ (2 / 3 : ℝ)) ^ 2 := by
      have : 0 ≤ (d.m * M ^ 2 * ε ^ (2 / 3 : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    exact (pow_le_pow_iff_left₀ hR0 (by positivity) (by norm_num)).1 h3
  have hAj : ∑ j, ‖A j‖ ^ 2 ≤ 8 * C₀ ^ 2 * M ^ 2 * ε ^ (2 / 3 : ℝ) := by
    have hw := sp_white d hm hc hS ρ
    have e : ∀ j, ‖A j‖ ^ 2 = 4 * ‖∑ k, ρ k * d.ξ j k‖ ^ 2 := fun j => by
      rw [hA, norm_neg, norm_mul, mul_pow]
      norm_num
    simp only [e, ← Finset.mul_sum]
    calc 4 * ∑ j, ‖∑ k, ρ k * d.ξ j k‖ ^ 2 ≤ 4 * (C₀ ^ 2 / d.m * (2 * d.m * M ^ 2 *
          ε ^ (2 / 3 : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (hw.trans ?_) (by norm_num)
          exact mul_le_mul_of_nonneg_left hR (by positivity)
      _ = 8 * C₀ ^ 2 * M ^ 2 * ε ^ (2 / 3 : ℝ) := by
          field_simp
          ring
  -- the `u` part
  have hBj : ∑ j, ‖B j‖ ^ 2 ≤ 4 * CW * M ^ 2 * ε := by
    have hΔ : ∀ j z, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
        2 * ‖d.u j z‖ ^ 2 + 2 * ‖d.u j x‖ ^ 2 := fun j z => by
      have h1 := Complex.abs_im_le_norm (d.u j z)
      have h2 := Complex.abs_im_le_norm (d.u j x)
      nlinarith [sq_abs (d.u j z).im, sq_abs (d.u j x).im, abs_nonneg (d.u j z).im,
        abs_nonneg (d.u j x).im, sq_nonneg ((d.u j z).im + (d.u j x).im)]
    have h1 : ∀ j, ‖B j‖ ^ 2 ≤ M * ∑ z, ‖d.C x z‖ ^ 2 *
        ((d.u j z).im - (d.u j x).im) ^ 2 := fun j => by
      have hc1 := sp_ccs_w Finset.univ (fun _ => (1 : ℝ)) (fun _ => one_pos) (fun z => d.C x z)
        (fun z => d.C x z * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z)
      simp only [div_one, one_mul] at hc1
      have eB : B j = ∑ z, d.C x z * (d.C x z * (((d.u j z).im - (d.u j x).im : ℝ) : ℂ) * f z) := by
        rw [hB]
        exact Finset.sum_congr rfl fun z _ => by ring
      rw [eB]
      refine hc1.trans ?_
      rw [hrow x]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hM.le
      rw [norm_mul, norm_mul, mul_pow, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have := pow_le_pow_left₀ (norm_nonneg _) (hf z) 2
      rw [one_pow] at this
      have h0 : 0 ≤ ‖d.C x z‖ ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 := by positivity
      nlinarith
    calc ∑ j, ‖B j‖ ^ 2 ≤ ∑ j, M * ∑ z, ‖d.C x z‖ ^ 2 * ((d.u j z).im - (d.u j x).im) ^ 2 :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = M * ∑ z, ‖d.C x z‖ ^ 2 * ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [Finset.mul_sum]
      _ ≤ M * ∑ z, ‖d.C x z‖ ^ 2 * (4 * CW * ε) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun z _ => ?_) hM.le
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          calc ∑ j, ((d.u j z).im - (d.u j x).im) ^ 2 ≤
                ∑ j, (2 * ‖d.u j z‖ ^ 2 + 2 * ‖d.u j x‖ ^ 2) :=
                Finset.sum_le_sum fun j _ => hΔ j z
            _ = 2 * (∑ j, ‖d.u j z‖ ^ 2) + 2 * ∑ j, ‖d.u j x‖ ^ 2 := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
            _ ≤ 2 * (CW * ε) + 2 * (CW * ε) := by linarith [hu z, hu x]
            _ = 4 * CW * ε := by ring
      _ = 4 * CW * M ^ 2 * ε := by
          rw [← Finset.sum_mul, hrow x]
          ring
  -- assembly
  have hsum : ∑ j, ‖∑ z, N j z * f z‖ ^ 2 = (∑ j, ‖A j + B j‖ ^ 2) / M ^ 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsplit j, norm_div, Complex.norm_real, Real.norm_of_nonneg hM.le, div_pow]
  rw [hsum, div_le_iff₀ (by positivity)]
  have hAB : ∑ j, ‖A j + B j‖ ^ 2 ≤ 2 * (∑ j, ‖A j‖ ^ 2) + 2 * ∑ j, ‖B j‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (A j) (B j)) 2
    nlinarith [sq_nonneg (‖A j‖ - ‖B j‖)]
  have hr : 0 ≤ ε ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε _
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg C₀) (sq_nonneg M)) hε,
    mul_nonneg (mul_nonneg hCW (sq_nonneg M)) hr]

/-- `ε = J₀/𝔪 ≥ 0` at a state of `BranchState`. -/
private theorem sp_eps_nonneg' {E γ Y a C₀ 𝔟 : ℝ} {ν : (Site l → ℝ) × ℝ → Site l → ℂ}
    {U : Set ((Site l → ℝ) × ℝ)} {p : (Site l → ℝ) × ℝ}
    (hst : BranchState E γ Y a C₀ 𝔟 ν U p) :
    0 ≤ (branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m :=
  sp_eps_nonneg hst.1.le hst.2.1.le p (ν p)

/-- At a state of `BranchState`: the entries of `𝒬` are `C²`, the rows of `|𝒬|` sum to `1`
(Ward), and the row bound for the noise of `𝒬` holds with `K₀ = 16C₀² + 8C_W` (§13.9). -/
private theorem sp_Qd_row (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    (∀ x z, ContDiffAt ℝ 2 (fun p' => (branchCl E γ Y ν p').Qd x z) p) ∧
    (∀ x, ∑ z, ‖(branchCl E γ Y ν p).Qd x z‖ ≤ 1) ∧
    ∀ x (f : Site l → ℂ), (∀ z, ‖f z‖ ≤ 1) →
      ∑ j, ‖∑ z, noiseCoef γ (fun p' => (branchCl E γ Y ν p').Qd x z) p j * f z‖ ^ 2 ≤
        K₀ * (((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) ^ (2 / 3 : ℝ) +
          (branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) := by
  obtain ⟨CW, hCW, hW⟩ := warm_inverse C₀ a hC₀ ha
  obtain ⟨CM, -, hM⟩ := cl_mixed
  refine ⟨16 * C₀ ^ 2 + 8 * CW, by positivity, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst
  obtain ⟨hγ, hY, h𝔟, hν, hp, hinv, hsize⟩ := id hst
  obtain ⟨hH, hHr, hroot, hG⟩ := sp_root hY hν hp
  set d := branchCl E γ Y ν p with hd
  have hm : 0 < d.m := by
    change 0 < 1 / (γ * Y)
    positivity
  have hβ : 0 < d.β := by
    change 0 < Y ^ 2 * remVar γ p.2
    exact mul_pos (by positivity) (mul_pos hγ (Real.exp_pos _))
  obtain ⟨hc, -, hrow⟩ := typicalImproveSteps_wardC hH hHr d hm hβ hroot hG
  have W := hW l ((Y : ℂ) • respHam p.1) (Y * E) 𝔟 d hH hHr hβ hm h𝔟 hroot hG hinv hsize
  have M := (hM l ((Y : ℂ) • respHam p.1) (Y * E) d hH hHr hβ hm hroot hG).1
  have hJ := sp_Jrow d hm hc
  have hy : ∀ w, 0 < d.y w := fun w => hroot.2.2 w
  have hε : 0 ≤ d.J 0 / d.m := by
    have h1 : 0 ≤ ∑ z, ‖d.C 0 z‖ ^ 4 / d.mass z :=
      Finset.sum_nonneg fun z _ => div_nonneg (by positivity) (hc z).le
    have h2 : 0 < d.m ^ 2 * d.mass 0 ^ 2 := by
      have := hc 0
      positivity
    have h0 : 0 ≤ d.J 0 := (mul_nonneg_iff_of_pos_left h2).1 (h1.trans (hJ 0))
    exact div_nonneg h0 hm.le
  have hM4 : ∀ q : Site l → ℂ, ∑ k, ‖(d.C *ᵥ q) k‖ ^ 4 / d.mass k ≤
      2 * d.m * (d.J 0 / d.m) ^ (1 / 3 : ℝ) * (∑ k, ‖q k‖ ^ 2) ^ 2 := fun q => by
    have := M q
    rw [sp_w4 (fun k => (hc k).le), sp_w2,
      show Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 4 = (Real.sqrt (∑ k, ‖q k‖ ^ 2) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _)] at this
    exact this
  refine ⟨fun x z => (sp_Qd_noise hst x z).1, fun x => ?_, fun x f hf => ?_⟩
  · have hM0 : 0 < d.m * d.mass x := mul_pos hm (hc x)
    have e : ∀ z, ‖d.Qd x z‖ = ‖d.C x z‖ ^ 2 / (d.m * d.mass x) := fun z => by
      have h := congrArg norm (sp_Qd_eq d hm.ne' hy x z)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hM0.le, norm_pow] at h
      rw [← h, mul_div_assoc, div_self hM0.ne', mul_one]
    simp only [e, ← Finset.sum_div, hrow x, div_self hM0.ne', le_refl]
  · exact sp_row_core d hm hc hrow hinv.2 hCW.le W.1 hM4 hJ hε x _
      (fun j z => (sp_Qd_noise hst x z).2 j) f hf

/-! ### The analytic powers `𝒬^k1` and their noise -/

/-- The noise of `𝒬^k1` by the product rule: `δ₀ = 0`, `δ_{k+1}(j) = L_j𝒬^k1 + 𝒬δ_k(j)`. -/
def startProb_dpow (A : Matrix (Site l) (Site l) ℂ) (L : Site l → Matrix (Site l) (Site l) ℂ) :
    ℕ → Site l → Site l → ℂ
  | 0 => fun _ _ => 0
  | k + 1 => fun j => L j *ᵥ (A ^ k *ᵥ fun _ => 1) + A *ᵥ startProb_dpow A L k j

/-- Rows of `|A|` summing to at most `1` keep `‖A^k1‖_∞ ≤ 1`. -/
private theorem sp_pow_sup (A : Matrix (Site l) (Site l) ℂ) (hA : ∀ x, ∑ b, ‖A x b‖ ≤ 1)
    (k : ℕ) (x : Site l) : ‖(A ^ k *ᵥ fun _ => (1 : ℂ)) x‖ ≤ 1 := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc ‖(A *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ ≤
          ∑ b, ‖A x b‖ * ‖(A ^ k *ᵥ fun _ => (1 : ℂ)) b‖ := by
          simp only [mulVec, dotProduct]
          exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => norm_mul _ _)
      _ ≤ ∑ b, ‖A x b‖ := Finset.sum_le_sum fun b _ =>
          mul_le_of_le_one_right (norm_nonneg _) (ih b)
      _ ≤ 1 := hA x

/-- `|∑_b A_xb δ_b|² ≤ (∑_b|A_xb|)·∑_b|A_xb||δ_b|²`. -/
private theorem sp_wcs (a : Site l → ℂ) (δ : Site l → ℂ) :
    ‖∑ b, a b * δ b‖ ^ 2 ≤ (∑ b, ‖a b‖) * ∑ b, ‖a b‖ * ‖δ b‖ ^ 2 := by
  have h1 : ‖∑ b, a b * δ b‖ ≤ ∑ b, Real.sqrt ‖a b‖ * (Real.sqrt ‖a b‖ * ‖δ b‖) :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun b _ => by
      rw [norm_mul, ← mul_assoc, Real.mul_self_sqrt (norm_nonneg _)])
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b => Real.sqrt ‖a b‖)
    (fun b => Real.sqrt ‖a b‖ * ‖δ b‖)
  simp only [mul_pow, Real.sq_sqrt (norm_nonneg _)] at h2
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- The product-rule bound (§13.9, the analytic powers of (14.6) [wa:triangular]): if the rows of
`|A|` sum to at most `1` and `∑_j|(L_jf)_x|² ≤ K` for `‖f‖_∞ ≤ 1`, then
`∑_j|δ_k(j)_x|² ≤ 4^kK`. -/
private theorem sp_dpow_bound (A : Matrix (Site l) (Site l) ℂ)
    (L : Site l → Matrix (Site l) (Site l) ℂ) (hA : ∀ x, ∑ b, ‖A x b‖ ≤ 1) {K : ℝ} (hK : 0 ≤ K)
    (hL : ∀ x (f : Site l → ℂ), (∀ z, ‖f z‖ ≤ 1) → ∑ j, ‖(L j *ᵥ f) x‖ ^ 2 ≤ K) (k : ℕ)
    (x : Site l) : ∑ j, ‖startProb_dpow A L k j x‖ ^ 2 ≤ 4 ^ k * K := by
  induction k generalizing x with
  | zero => simp [startProb_dpow, hK]
  | succ k ih =>
    have hA0 : ∀ b, 0 ≤ ‖A x b‖ := fun b => norm_nonneg _
    have h1 : ∀ j, ‖startProb_dpow A L (k + 1) j x‖ ^ 2 ≤
        2 * ‖(L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ ^ 2 +
          2 * ∑ b, ‖A x b‖ * ‖startProb_dpow A L k j b‖ ^ 2 := fun j => by
      simp only [startProb_dpow, Pi.add_apply]
      have ha := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le
        ((L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x) ((A *ᵥ startProb_dpow A L k j) x)) 2
      have hb : ‖(A *ᵥ startProb_dpow A L k j) x‖ ^ 2 ≤
          ∑ b, ‖A x b‖ * ‖startProb_dpow A L k j b‖ ^ 2 := by
        have := sp_wcs (fun b => A x b) (startProb_dpow A L k j)
        have hs : 0 ≤ ∑ b, ‖A x b‖ * ‖startProb_dpow A L k j b‖ ^ 2 :=
          Finset.sum_nonneg fun b _ => mul_nonneg (hA0 b) (sq_nonneg _)
        exact this.trans (mul_le_of_le_one_left hs (hA x))
      nlinarith [sq_nonneg (‖(L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ -
        ‖(A *ᵥ startProb_dpow A L k j) x‖)]
    have h2 := hL x (A ^ k *ᵥ fun _ => (1 : ℂ)) (sp_pow_sup A hA k)
    have h3 : ∑ j, ∑ b, ‖A x b‖ * ‖startProb_dpow A L k j b‖ ^ 2 ≤ 4 ^ k * K := by
      rw [Finset.sum_comm]
      calc ∑ b, ∑ j, ‖A x b‖ * ‖startProb_dpow A L k j b‖ ^ 2 =
            ∑ b, ‖A x b‖ * ∑ j, ‖startProb_dpow A L k j b‖ ^ 2 :=
            Finset.sum_congr rfl fun b _ => (Finset.mul_sum _ _ _).symm
        _ ≤ ∑ b, ‖A x b‖ * (4 ^ k * K) :=
            Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ih b) (hA0 b)
        _ = (∑ b, ‖A x b‖) * (4 ^ k * K) := (Finset.sum_mul _ _ _).symm
        _ ≤ 4 ^ k * K := mul_le_of_le_one_left (by positivity) (hA x)
    calc ∑ j, ‖startProb_dpow A L (k + 1) j x‖ ^ 2 ≤ ∑ j, (2 * ‖(L j *ᵥ (A ^ k *ᵥ
          fun _ => (1 : ℂ))) x‖ ^ 2 + 2 * ∑ b, ‖A x b‖ * ‖startProb_dpow A L k j b‖ ^ 2) :=
          Finset.sum_le_sum fun j _ => h1 j
      _ = 2 * (∑ j, ‖(L j *ᵥ (A ^ k *ᵥ fun _ => (1 : ℂ))) x‖ ^ 2) +
          2 * ∑ j, ∑ b, ‖A x b‖ * ‖startProb_dpow A L k j b‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ 2 * K + 2 * (4 ^ k * K) := by linarith
      _ ≤ 4 ^ (k + 1) * K := by
          have : (1 : ℝ) ≤ 4 ^ k := one_le_pow₀ (by norm_num)
          rw [pow_succ]
          nlinarith

/-- The derivative of `F(Z)^k1` along `e_j`, scaled by `c`, is `δ_k(j)` with
`L_j = c∂_{Z_j}F`. -/
private theorem sp_dpow_fderiv (F : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ)
    (X : Site l → ℝ) (hF : ∀ a b, DifferentiableAt ℝ (fun Z => F Z a b) X) (c : ℂ)
    (L : Site l → Matrix (Site l) (Site l) ℂ)
    (hL : ∀ j a b, L j a b = c * fderiv ℝ (fun Z => F Z a b) X (Pi.single j 1)) (k : ℕ) :
    (∀ a, DifferentiableAt ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) a) X) ∧
    ∀ j a, c * fderiv ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) a) X (Pi.single j 1) =
      startProb_dpow (F X) L k j a := by
  induction k with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    refine ⟨fun a => differentiableAt_const _, fun j a => ?_⟩
    simp [startProb_dpow]
  | succ k ih =>
    have e : ∀ Z a, (F Z ^ (k + 1) *ᵥ fun _ => (1 : ℂ)) a =
        ∑ b, F Z a b * (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b := fun Z a => by
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    have hfun : ∀ a, (fun Z => (F Z ^ (k + 1) *ᵥ fun _ => (1 : ℂ)) a) =
        fun Z => ∑ b, F Z a b * (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b := fun a => funext fun Z => e Z a
    have hd : ∀ a, HasFDerivAt (fun Z => ∑ b, F Z a b * (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b)
        (∑ b, (F X a b • fderiv ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) b) X +
          (F X ^ k *ᵥ fun _ => (1 : ℂ)) b • fderiv ℝ (fun Z => F Z a b) X)) X := fun a =>
      HasFDerivAt.fun_sum fun b _ => (hF a b).hasFDerivAt.mul (ih.1 b).hasFDerivAt
    refine ⟨fun a => ?_, fun j a => ?_⟩
    · rw [hfun a]
      exact (hd a).differentiableAt
    · rw [hfun a, (hd a).fderiv]
      simp only [startProb_dpow, Pi.add_apply, mulVec, dotProduct, FunLike.coe_sum,
        Finset.sum_apply, add_apply, smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => ?_
      have h2 := ih.2 j b
      simp only [mulVec, dotProduct] at h2
      rw [hL j a b, ← h2, ← Finset.mul_sum]
      ring

/-- At a state of `BranchState`, the analytic powers `𝒬^k1` are differentiable in `Z`, and
`β∑_j|∂_{Z_j}(𝒬^k1)_x|² ≤ 4^kK₀(ε^{2/3} + ε)` (§13.9, (14.6) [wa:triangular]). -/
private theorem sp_pow_node (C₀ a : ℝ) (hC₀ : 1 ≤ C₀) (ha : 0 < a) : ∃ K₀ : ℝ, 0 < K₀ ∧
    ∀ (l : ℕ) [NeZero l] (E γ Y 𝔟 : ℝ) (ν : (Site l → ℝ) × ℝ → Site l → ℂ)
      (U : Set ((Site l → ℝ) × ℝ)) (p : (Site l → ℝ) × ℝ), BranchState E γ Y a C₀ 𝔟 ν U p →
    ∀ k : ℕ,
    (∀ x, DifferentiableAt ℝ
      (fun Z => ((branchCl E γ Y ν (Z, p.2)).Qd ^ k *ᵥ fun _ => (1 : ℂ)) x) p.1) ∧
    ∀ x, remVar γ p.2 * ∑ j, ‖fderiv ℝ
      (fun Z => ((branchCl E γ Y ν (Z, p.2)).Qd ^ k *ᵥ fun _ => (1 : ℂ)) x) p.1
        (Pi.single j 1)‖ ^ 2 ≤
      4 ^ k * (K₀ * (((branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m) ^ (2 / 3 : ℝ) +
        (branchCl E γ Y ν p).J 0 / (branchCl E γ Y ν p).m)) := by
  obtain ⟨K₀, hK₀, hR⟩ := sp_Qd_row C₀ a hC₀ ha
  refine ⟨K₀, hK₀, ?_⟩
  intro l _ E γ Y 𝔟 ν U p hst k
  obtain ⟨hs, hA, hrow⟩ := hR l E γ Y 𝔟 ν U p hst
  have hγ : 0 < γ := hst.1
  set F : (Site l → ℝ) → Matrix (Site l) (Site l) ℂ := fun Z => (branchCl E γ Y ν (Z, p.2)).Qd
    with hFdef
  have hF : ∀ a b, DifferentiableAt ℝ (fun Z => F Z a b) p.1 := fun a b =>
    (sp_sZ (hs a b)).differentiableAt (by norm_num)
  set c : ℂ := ((Real.sqrt (remVar γ p.2) : ℝ) : ℂ) with hc
  set L : Site l → Matrix (Site l) (Site l) ℂ := fun j =>
    of fun a b => noiseCoef γ (fun p' => (branchCl E γ Y ν p').Qd a b) p j with hLdef
  have hL : ∀ j a b, L j a b = c * fderiv ℝ (fun Z => F Z a b) p.1 (Pi.single j 1) :=
    fun j a b => rfl
  obtain ⟨hd, he⟩ := sp_dpow_fderiv F p.1 hF c L hL k
  refine ⟨hd, fun x => ?_⟩
  have hFp : F p.1 = (branchCl E γ Y ν p).Qd := rfl
  have hb := sp_dpow_bound (F p.1) L (by rw [hFp]; exact hA) (mul_nonneg hK₀.le
    (add_nonneg (Real.rpow_nonneg (sp_eps_nonneg' hst) _) (sp_eps_nonneg' hst)))
    (fun x f hf => by
      have := hrow x f hf
      simpa only [hLdef, mulVec, dotProduct, of_apply] using this) k x
  have hβ : 0 ≤ remVar γ p.2 := mul_nonneg hγ.le (Real.exp_pos _).le
  have e : ∀ j, remVar γ p.2 * ‖fderiv ℝ (fun Z => (F Z ^ k *ᵥ fun _ => (1 : ℂ)) x) p.1
      (Pi.single j 1)‖ ^ 2 = ‖startProb_dpow (F p.1) L k j x‖ ^ 2 := fun j => by
    rw [← he j x, norm_mul, mul_pow, hc, Complex.norm_real, Real.norm_of_nonneg
      (Real.sqrt_nonneg _), Real.sq_sqrt hβ]
  rw [Finset.mul_sum, Finset.sum_congr rfl fun j _ => e j]
  exact hb

/-! ### Measurability of the coefficients -/

/-- Complex matrix inversion is Borel. -/
private theorem sp_meas_inv {α : Type*} [MeasurableSpace α]
    {M : α → Matrix (Site l) (Site l) ℂ} (h : Measurable M) : Measurable fun a => (M a)⁻¹ := by
  have e : (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) =
      fun A => Ring.inverse A.det • A.adjugate := by
    funext A
    rw [Matrix.inv_def]
  have hi : Measurable (fun A : Matrix (Site l) (Site l) ℂ => A⁻¹) := by
    rw [e]
    simp only [Ring.inverse_eq_inv']
    exact ((continuous_id.matrix_det).measurable.inv).smul
      (continuous_id.matrix_adjugate).measurable
  exact hi.comp h

section Limits

variable {α : Type*} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']

open Filter Topology

/-- A directional derivative, taken where the function is differentiable and `0` elsewhere,
is measurable when every translate along the direction is. -/
private theorem sp_meas_fderiv {mα : MeasurableSpace α} {f : α → E' → ℂ} {x : α → E'}
    {S : Set α} (hS : MeasurableSet S) (u : E')
    (hf : ∀ t : ℝ, Measurable fun ω => f ω (x ω + t • u))
    (hd : ∀ ω ∈ S, DifferentiableAt ℝ (f ω) (x ω)) :
    Measurable (S.indicator fun ω => fderiv ℝ (f ω) (x ω) u) := by
  have h0 : Measurable fun ω => f ω (x ω) := by simpa using hf 0
  refine measurable_of_tendsto_metrizable (f := fun N : ℕ => S.indicator fun ω =>
    ((N : ℝ) + 1) • (f ω (x ω + ((N : ℝ) + 1)⁻¹ • u) - f ω (x ω))) (fun N => ?_) ?_
  · exact (((hf _).sub h0).const_smul ((N : ℝ) + 1)).indicator hS
  · rw [tendsto_pi_nhds]
    intro ω
    by_cases hω : ω ∈ S
    · simp only [Set.indicator_of_mem hω]
      exact ((hd ω hω).hasFDerivAt.lim_real u).comp
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    · simp only [Set.indicator_of_notMem hω]
      exact tendsto_const_nhds

end Limits

section Grid

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The native diagonal at a node `j ≤ k` is measurable for the past at `k`. -/
private theorem sp_gridX_meas (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) :
    Measurable[gridPast k]
      (fun (ω : GridSpace (Site l) n Ωs) (x : Site l) => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  refine Measurable.of_eval fun x => ?_
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

end Grid

/-- The entries of `𝒬^k1` of the data of §13 are Borel functions of the state and the field. -/
private theorem sp_Qpow_borel (E γ Y : ℝ) (k : ℕ) (x : Site l) :
    Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      ((clData E γ Y q.1 q.2).Qd ^ k *ᵥ fun _ => (1 : ℂ)) x := by
  have hP : Continuous fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2 := by
    simp only [fieldPencil, respHam, remVar]
    fun_prop
  have hGm := sp_meas_inv hP.measurable
  have hQ : ∀ a b, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
      (clData E γ Y q.1 q.2).Qd a b := fun a b => by
    have hG : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ a b :=
      (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hGm)
    have hβ : Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (((Y ^ 2 * remVar γ q.1.2 : ℝ)) : ℂ) := by
      refine Complex.measurable_ofReal.comp ?_
      simp only [remVar]
      fun_prop
    have hy : ∀ w, Measurable fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        (q.2 w / (Y : ℂ)).im := fun w => by
      refine Complex.measurable_im.comp ?_
      exact ((measurable_pi_apply w).comp measurable_snd).div_const _
    have e : (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) => (clData E γ Y q.1 q.2).Qd a b) =
        fun q => (((Y ^ 2 * remVar γ q.1.2 : ℝ)) : ℂ) *
          (((Y⁻¹ : ℝ) : ℂ) * (fieldPencil (respHam q.1.1) E (remVar γ q.1.2) q.2)⁻¹ a b) ^ 2 *
          ((((q.2 b / (Y : ℂ)).im / (q.2 a / (Y : ℂ)).im : ℝ)) : ℂ) := rfl
    rw [e]
    exact (hβ.mul ((measurable_const.mul hG).pow_const 2)).mul
      (Complex.measurable_ofReal.comp ((hy b).div (hy a)))
  induction k generalizing x with
  | zero =>
    simp only [pow_zero, Matrix.one_mulVec]
    exact measurable_const
  | succ k ih =>
    have e : (fun q : ((Site l → ℝ) × ℝ) × (Site l → ℂ) =>
        ((clData E γ Y q.1 q.2).Qd ^ (k + 1) *ᵥ fun _ => (1 : ℂ)) x) = fun q =>
        ∑ b, (clData E γ Y q.1 q.2).Qd x b *
          ((clData E γ Y q.1 q.2).Qd ^ k *ᵥ fun _ => (1 : ℂ)) b := by
      funext q
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      rfl
    rw [e]
    exact Finset.measurable_sum _ fun b _ => (hQ x b).mul (ih b)

omit [NeZero l] in
/-- The derivative of a diagonal function is the diagonal of the derivatives. -/
private theorem sp_fderiv_diag (v : (Site l → ℝ) → Site l → ℂ) (X e : Site l → ℝ) :
    (of fun a b => fderiv ℝ (fun Z => diagonal (v Z) a b) X e) =
      diagonal fun a => fderiv ℝ (fun Z => v Z a) X e := by
  ext a b
  by_cases h : a = b
  · subst h
    simp
  · simp [diagonal_apply_ne _ h]

/-- The union bound of the three tests at tolerance `r = 𝔟^{−d₀/100}` with
`σ² = C_t T φ`, `T = d₀ log 𝔟`, `φ = 2𝔟^{−d₀/30}`, `d₀ = 10⁻¹⁰`: `r²/(8σ²) = 𝔟^{d₀/75}/(16C_tT)`,
and `3 · 2c e^{−r²/(8σ²)} ≤ 𝔪^{−D_*}` once `c ≤ 𝔪^{2C_L}` and `𝔟^{d₀/75}` dominates. -/
private theorem sp_final {𝔪 𝔟 Ct DS CL Ab c : ℝ} (h𝔪 : 0 < 𝔪) (h𝔟 : 0 < 𝔟)
    (hlog𝔟 : 1 ≤ Real.log 𝔟) (hCt : 0 < Ct) (hK : 0 ≤ DS + 2 * CL) (hAb : 0 ≤ Ab)
    (hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟) (hc : c ≤ 𝔪 ^ (2 * CL))
    (h3 : 16 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + Real.log 𝔟) ^ 2 ≤
      𝔟 ^ ((1e-10 : ℝ) / 75)) :
    3 * (2 * c * Real.exp (-(𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
      (8 * (Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))))))) ≤
      𝔪 ^ (-DS) := by
  rw [neg_div]
  set u := Real.log 𝔟 with hu
  set X := (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 /
    (8 * (Ct * ((1e-10 : ℝ) * u) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))))) with hXdef
  have hu0 : 0 < u := by linarith
  have hX : X = 𝔟 ^ ((1e-10 : ℝ) / 75) / (16 * Ct * 1e-10 * u) := by
    have e1 : (𝔟 ^ (-((1e-10 : ℝ) / 100))) ^ 2 = 𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h𝔟.le]
      norm_num
    have e2 : 𝔟 ^ ((1e-10 : ℝ) / 75) * 𝔟 ^ (-((1e-10 : ℝ) / 30)) =
        𝔟 ^ (-((1e-10 : ℝ) / 50)) := by
      rw [← Real.rpow_add h𝔟]
      norm_num
    have hp : 0 < 𝔟 ^ (-((1e-10 : ℝ) / 30)) := Real.rpow_pos_of_pos h𝔟 _
    rw [hXdef, e1, ← e2]
    field_simp
    ring
  have hlog6 : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
  have hKA : 0 ≤ (DS + 2 * CL) * Ab := mul_nonneg hK hAb
  have hXlow : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have h1 : Real.log 6 + (DS + 2 * CL) * Real.log 𝔪 ≤
        Real.log 6 + (DS + 2 * CL) * Ab * u := by
      have := mul_le_mul_of_nonneg_left hlogA hK
      linarith
    have h2 : u * (Real.log 6 + (DS + 2 * CL) * Ab * u) ≤
        (Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2 := by
      have a1 : Real.log 6 * u ≤ Real.log 6 * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hlog6
      have a2 : (DS + 2 * CL) * Ab * u ^ 2 ≤ (DS + 2 * CL) * Ab * (1 + u) ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) hKA
      nlinarith
    have h4 : 0 ≤ 16 * Ct * 1e-10 := by positivity
    calc (Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) * (16 * Ct * 1e-10 * u) ≤
          (Real.log 6 + (DS + 2 * CL) * Ab * u) * (16 * Ct * 1e-10 * u) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = 16 * Ct * 1e-10 * (u * (Real.log 6 + (DS + 2 * CL) * Ab * u)) := by ring
      _ ≤ 16 * Ct * 1e-10 * ((Real.log 6 + (DS + 2 * CL) * Ab) * (1 + u) ^ 2) :=
          mul_le_mul_of_nonneg_left h2 h4
      _ = _ := by ring
      _ ≤ _ := h3
  have hE : Real.exp (-X) ≤ (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
    calc Real.exp (-X) ≤ Real.exp (-(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪)) :=
          Real.exp_le_exp.2 (by linarith)
      _ = (1 / 6) * 𝔪 ^ (-(DS + 2 * CL)) := by
        have e : -(Real.log 6 + (DS + 2 * CL) * Real.log 𝔪) =
            -Real.log 6 + Real.log 𝔪 * (-(DS + 2 * CL)) := by ring
        rw [e, Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num),
          ← Real.rpow_def_of_pos h𝔪]
        ring
  have hpow : 𝔪 ^ (2 * CL) * 𝔪 ^ (-(DS + 2 * CL)) = 𝔪 ^ (-DS) := by
    rw [← Real.rpow_add h𝔪]
    ring_nf
  have hexp := Real.exp_pos (-X)
  have hm1 : 0 ≤ 𝔪 ^ (2 * CL) := Real.rpow_nonneg h𝔪.le _
  calc 3 * (2 * c * Real.exp (-X)) ≤ 3 * (2 * 𝔪 ^ (2 * CL) * Real.exp (-X)) := by
        have := mul_le_mul_of_nonneg_right hc hexp.le
        linarith
    _ ≤ 3 * (2 * 𝔪 ^ (2 * CL) * ((1 / 6) * 𝔪 ^ (-(DS + 2 * CL)))) := by
        have := mul_le_mul_of_nonneg_left hE hm1
        linarith
    _ = 𝔪 ^ (-DS) := by
        rw [← hpow]
        ring

/-! ### The coefficients of the start tests -/

/-- A diagonal coefficient has the same bracket as its adjoint. -/
private theorem sp_diag_adj {A : Matrix (Site l) (Site l) ℂ} (hA : ∀ a b, a ≠ b → A a b = 0)
    (w : Site l → ℂ) : ∑ p, ‖(Aᴴ *ᵥ w) p‖ ^ 2 = ∑ p, ‖(A *ᵥ w) p‖ ^ 2 := by
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (Aᴴ *ᵥ w) p = star (A p p) * w p := by
    simp only [mulVec, dotProduct, conjTranspose_apply]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA q p hq, star_zero, zero_mul])
      (by simp)]
  have h2 : (A *ᵥ w) p = A p p * w p := by
    simp only [mulVec, dotProduct]
    rw [Finset.sum_eq_single p (fun q _ hq => by rw [hA p q (Ne.symm hq), zero_mul])
      (by simp)]
  rw [h1, h2, norm_mul, norm_mul, norm_star]

/-- Reading real matrices in `ℂ` commutes with products. -/
private theorem sp_ofReal_mul (A B : Matrix (Site l) (Site l) ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext a b
  simp [Matrix.mul_apply]

omit [NeZero l] in
/-- The adjoint of a real matrix read in `ℂ` is its transpose. -/
private theorem sp_ofReal_ct (A : Matrix (Site l) (Site l) ℝ) :
    (A.map Complex.ofReal)ᴴ = Aᵀ.map Complex.ofReal := by
  ext a b
  simp [conjTranspose_apply]

/-- The normalization `U_r^{−1/2}` of (13.14) [cl:primitive], read in `ℂ`. -/
def startProb_Uh (E 𝔪 : ℝ) (m : ℂ) (r : ℝ) : Matrix (Site l) (Site l) ℂ :=
  (cfc (fun t : ℝ => (Real.sqrt t)⁻¹)
    (refU (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).Lap
      ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).β /
        (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) r)).map Complex.ofReal

section Coef

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

/-- The coefficient of the test of `U_r^{−1/2}𝒦U_r^{−1/2}` (13.14) [cl:primitive] at node `j`:
`U_r^{−1/2}∂_{Z_y}𝒦U_r^{−1/2}` at nodes with `s₂ ≤ s_j ≤ r`, `0` elsewhere. -/
def startProb_BK (E 𝔪 cg ρ s₂ r : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if s₂ ≤ gridTime g j ∧ gridTime g j ≤ r then
    startProb_Uh E 𝔪 m r * comparisonStep_linProc E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y ω * startProb_Uh E 𝔪 m r
  else 0

/-- The coefficient of the test of `diag(𝒬^k1)` (14.6) [wa:triangular] at node `j`:
`∂_{Z_y}diag(𝒬^k1)` at good nodes with `s₂ ≤ s_j`, `0` elsewhere. -/
def startProb_Bpow (E 𝔪 cg ρ s₂ : ℝ) (m : ℂ) (g : GridNodes n) (k j : ℕ) (y : Site l)
    (ω : GridSpace (Site l) n Ωs) : Matrix (Site l) (Site l) ℂ := by
  classical
  exact if comparisonStep_good E 𝔪 cg ρ m g ω j ∧ s₂ ≤ gridTime g j then
    of fun a b => fderiv ℝ (fun Z => diagonal ((clData E (1 / 𝔪) m.im (Z, gridTime g j)
      (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd ^ k *ᵥ
        fun _ => (1 : ℂ)) a b) (gridX g (1 / 𝔪) j ω) (Pi.single y 1)
  else 0

/-- The coefficient of `U_r^{−1/2}𝒦U_r^{−1/2}` is measurable for the past. -/
private theorem sp_BK_meas (E 𝔪 cg ρ s₂ r : ℝ) (m : ℂ) (g : GridNodes n) (j : ℕ) (y : Site l)
    (hK : Measurable[gridPast j] (comparisonStep_linProc (Ωs := Ωs) E 𝔪 cg ρ m g
      (fun d => (offConstInv d.Lap).map fun r => (r : ℂ)) j y)) :
    Measurable[gridPast j] (startProb_BK (Ωs := Ωs) E 𝔪 cg ρ s₂ r m g j y) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  by_cases hc : s₂ ≤ gridTime g j ∧ gridTime g j ≤ r
  · have e : startProb_BK (Ωs := Ωs) E 𝔪 cg ρ s₂ r m g j y = fun ω => startProb_Uh E 𝔪 m r *
        comparisonStep_linProc E 𝔪 cg ρ m g (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
          j y ω * startProb_Uh E 𝔪 m r := by
      funext ω
      unfold startProb_BK
      exact ite_eq_left_of_eq_true _ _ (eq_true hc)
    rw [e]
    refine Measurable.of_eval_matrix _ fun a b => ?_
    simp only [Matrix.mul_apply]
    exact Finset.measurable_sum _ fun c _ => (Finset.measurable_sum _ fun d _ =>
      (measurable_const.mul hK.eval_matrix)).mul measurable_const
  · have e : startProb_BK (Ωs := Ωs) E 𝔪 cg ρ s₂ r m g j y = fun _ => 0 := by
      funext ω
      unfold startProb_BK
      exact ite_eq_right_of_eq_false _ _ (eq_false hc)
    rw [e]
    exact measurable_const

/-- The coefficient of `diag(𝒬^k1)` is measurable for the past. -/
private theorem sp_Bpow_meas (E 𝔪 cg ρ s₂ : ℝ) (m : ℂ) (g : GridNodes n) (k j : ℕ) (y : Site l)
    (hS : MeasurableSet[gridPast j]
      {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j})
    (hd : ∀ ω : GridSpace (Site l) n Ωs, comparisonStep_good E 𝔪 cg ρ m g ω j → ∀ a,
      DifferentiableAt ℝ (fun Z => ((clData E (1 / 𝔪) m.im (Z, gridTime g j)
        (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd ^ k
          *ᵥ fun _ => (1 : ℂ)) a) (gridX g (1 / 𝔪) j ω)) :
    Measurable[gridPast j] (startProb_Bpow (Ωs := Ωs) E 𝔪 cg ρ s₂ m g k j y) := by
  classical
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast j
  set S := {ω : GridSpace (Site l) n Ωs | comparisonStep_good E 𝔪 cg ρ m g ω j ∧
    s₂ ≤ gridTime g j} with hSdef
  have hS' : MeasurableSet S := by
    by_cases h : s₂ ≤ gridTime g j
    · simpa [hSdef, h] using hS
    · simp [hSdef, h]
  have hZ : Measurable (fun ω : GridSpace (Site l) n Ωs => gridX g (1 / 𝔪) j ω) :=
    sp_gridX_meas g _ le_rfl
  have hν := (rootPath_measurable (l := l) (Ωs := Ωs) E (1 / 𝔪) ρ m g j).2
  have hfm : ∀ a, ∀ z : GridSpace (Site l) n Ωs → Site l → ℝ, Measurable z →
      Measurable (fun ω => ((clData E (1 / 𝔪) m.im (z ω, gridTime g j)
        (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) (z ω))).Qd
          ^ k *ᵥ fun _ => (1 : ℂ)) a) := by
    intro a z hz
    have h2 : Measurable fun ω : GridSpace (Site l) n Ωs => (((z ω, gridTime g j),
        (rootPath E (1 / 𝔪) ρ m g ω j).getD 0) : ((Site l → ℝ) × ℝ) × (Site l → ℂ)) :=
      (hz.prodMk measurable_const).prodMk hν
    have h3 := (contStep_measurable (l := l) E (1 / 𝔪) ρ).2.comp h2
    have h4 := (sp_Qpow_borel E (1 / 𝔪) m.im k a).comp (h2.fst.prodMk h3)
    simp only [Function.comp_def] at h4
    exact h4
  refine Measurable.of_eval_matrix _ fun a b => ?_
  by_cases hab : a = b
  · subst hab
    have e : (fun ω : GridSpace (Site l) n Ωs => startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω a a) =
        S.indicator (fun ω => fderiv ℝ (fun Z => ((clData E (1 / 𝔪) m.im (Z, gridTime g j)
          (localRoot E (1 / 𝔪) ρ (gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd
            ^ k *ᵥ fun _ => (1 : ℂ)) a) (gridX g (1 / 𝔪) j ω) (Pi.single y 1)) := by
      funext ω
      by_cases h : ω ∈ S
      · rw [Set.indicator_of_mem h]
        have h' : comparisonStep_good E 𝔪 cg ρ m g ω j ∧ s₂ ≤ gridTime g j := h
        simp only [startProb_Bpow, h', and_self, ↓reduceIte, of_apply, diagonal_apply_eq]
      · rw [Set.indicator_of_notMem h]
        have h' : ¬ (comparisonStep_good E 𝔪 cg ρ m g ω j ∧ s₂ ≤ gridTime g j) := h
        simp only [startProb_Bpow, h', ↓reduceIte]
        rfl
    rw [e]
    exact sp_meas_fderiv hS' _ (fun t => hfm a _ (hZ.add measurable_const))
      fun ω hω => hd ω hω.1 a
  · have e : (fun ω : GridSpace (Site l) n Ωs => startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω a b) =
        fun _ => 0 := by
      funext ω
      unfold startProb_Bpow
      split_ifs
      · simp [diagonal_apply_ne _ hab]
      · rfl
    rw [e]
    exact measurable_const

end Coef

/-- The bracket of a diagonal coefficient: if `v ≤ βΔs` and `β∑_y|D_{y,p}|² ≤ K` at every `p`,
then `v∑_y‖diag(D_y)w‖² ≤ K‖w‖²Δs`. -/
private theorem sp_powBound (D : Site l → Site l → ℂ) {v β Δs K : ℝ} (hv : v ≤ β * Δs)
    (hΔs : 0 ≤ Δs) (hD : ∀ p, β * ∑ y, ‖D y p‖ ^ 2 ≤ K) (w : Site l → ℂ) :
    v * ∑ y, ∑ p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 ≤ K * (∑ p, ‖w p‖ ^ 2) * Δs := by
  have e : ∀ y p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 = ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 := fun y p => by
    rw [mulVec_diagonal, norm_mul, mul_pow]
  simp only [e]
  have h0 : 0 ≤ ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
  calc v * ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 ≤ β * Δs * ∑ y, ∑ p, ‖D y p‖ ^ 2 * ‖w p‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hv h0
    _ = Δs * ∑ p : Site l, ‖w p‖ ^ 2 * (β * ∑ y : Site l, ‖D y p‖ ^ 2) := by
        rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ => by ring
    _ ≤ Δs * ∑ p : Site l, ‖w p‖ ^ 2 * K := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
        mul_le_mul_of_nonneg_left (hD p) (sq_nonneg _)) hΔs
    _ = K * (∑ p, ‖w p‖ ^ 2) * Δs := by
        rw [← Finset.sum_mul]
        ring

/-- A function `C³` on the box `‖q₁ − p₁‖ + |q₂ − p₂| < c` is differentiable in `Z` at `p`. -/
private theorem sp_open_diff {f : (Site l → ℝ) × ℝ → ℂ} {p : (Site l → ℝ) × ℝ} {c : ℝ}
    (hc : 0 < c) (hf : ContDiffOn ℝ 3 f {q | ‖q.1 - p.1‖ + |q.2 - p.2| < c}) :
    DifferentiableAt ℝ (fun Z => f (Z, p.2)) p.1 := by
  have hO : IsOpen {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < c} :=
    isOpen_lt (by fun_prop) continuous_const
  have hp : p ∈ {q : (Site l → ℝ) × ℝ | ‖q.1 - p.1‖ + |q.2 - p.2| < c} := by
    simp [hc]
  have h := ((hf.contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num))
  exact h.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const _))

set_option maxHeartbeats 1000000 in
-- the node brackets, the coefficients and the union bound share one context
/-- The start tests fail on the successful history of §13 with probability at most `𝔪^{−D_*}`
(§13.9, the primitive tests of (13.14) [cl:primitive] and (14.6) [wa:triangular] on `[s₀/2, s₀]`):
the normalized inverse at the endpoints `r` and the analytic powers `j < j_max` are martingale
primitives with brackets `≤ C_tφΔs` at the nodes of `ClGood'` after `s₀/2`, and the union bound of
the `≤ s₀ + 2 + j_max ≤ 3𝔪` primitive tests closes. -/
private theorem sp_fail (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) :
    ∀ Ca Cs Bs CL DS Ab aρ : ℝ, 0 < Cs → 0 < Bs → 4 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ →
    ∀ jmax : ℕ, ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapHyp l 𝔪 E m cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 →
    (gridMeasure P).real (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g \
      startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g) ≤ 𝔪 ^ (-DS) := by
  classical
  intro Ca Cs Bs CL DS Ab aρ hCs hBs hCL hDS hAb haρ jmax
  obtain ⟨C₁, A₁, C₂, 𝔪₁, -, -, hC₂, hPc⟩ :=
    comparisonStep_procCaps aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪₂, hMs⟩ := comparisonStep_measurable aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨𝔪₃, -, hBr⟩ := comparisonNode_branch aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  obtain ⟨C₃, A₃, 𝔪₅, hC₃, -, hCp⟩ :=
    comparisonNode_caps aE cg Cg CL 1 aρ haE hcg hCL (by norm_num) haρ
  have hmc : 0 < min 1 cg := lt_min one_pos hcg
  have hmc1 : min 1 cg ≤ 1 := min_le_left _ _
  have hCa : 1 ≤ 4 / min 1 cg := by
    rw [le_div_iff₀ hmc]
    linarith
  obtain ⟨K₀, hK₀, hPow⟩ := sp_pow_node (4 / min 1 cg) (2 * CL + 10) hCa (by linarith)
  obtain ⟨𝔪₄, hSc⟩ := late_scales aE haE
  set Ct : ℝ := 2 * C₂ + 4 ^ jmax * K₀ with hCt
  have hCt0 : 0 < Ct := by positivity
  obtain ⟨b₁, hb₁⟩ := sp_ev ((1e-10 : ℝ) / 75)
    (16 * Ct * 1e-10 * (Real.log 6 + (DS + 2 * (CL + 1 / 2)) * Ab)) (by norm_num)
  obtain ⟨b₂, hb₂⟩ := sp_ev ((1e-10 : ℝ) / 80) 5 (by norm_num)
  obtain ⟨u₀, hu₀⟩ := sp_ev 1 (12 * (1 + |Real.log Ab|) / (1e-10 : ℝ)) one_pos
  obtain ⟨x₁, hx₁⟩ := sp_ev (1 / 2) Bs (by norm_num)
  set B₀ : ℝ := max (max b₁ b₂) (max (Real.exp (max 1 u₀)) 1) with hB₀
  set c₀ : ℝ := min aE 1 / (4 * Real.pi) with hc₀
  have hc₀0 : 0 < c₀ := by
    have : 0 < min aE 1 := lt_min haE one_pos
    positivity
  set L : ℝ := max 1 ((8 * Cs / min 1 cg) ^ (1 / (0.15 : ℝ))) with hL
  refine ⟨max (max (max (max 𝔪₁ 𝔪₂) (max 𝔪₃ 𝔪₄)) (max 𝔪₅ ((jmax : ℝ) + 2)))
    (max (max (B₀ ^ Ab) (Real.exp (L / c₀))) (max x₁ (Real.exp 1))), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l _ hl hlC E hE m hm hgap n Ωs _ P _ g hT
  obtain ⟨⟨⟨⟨h𝔪1, h𝔪2⟩, h𝔪3, h𝔪4⟩, h𝔪5, h𝔪j⟩, ⟨h𝔪B, h𝔪L⟩, h𝔪x, h𝔪e⟩ := by
    simp only [max_le_iff] at h𝔪
    exact h𝔪
  set ρ : ℝ := ((l : ℝ) ^ 2) ^ (-aρ) with hρ
  -- scales
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1
    linarith
  have h𝔪2' : 2 ≤ 𝔪 := le_trans hexp1 h𝔪e
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hlog𝔪 : 1 ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪e
  obtain ⟨hYlo, hYhi⟩ := hSc 𝔪 h𝔪4 l hl E hE m hm
  have hLc : L ≤ c₀ * Real.log 𝔪 := by
    have h1 : L / c₀ ≤ Real.log 𝔪 := (Real.le_log_iff_exp_le h𝔪0).2 h𝔪L
    rw [div_le_iff₀ hc₀0] at h1
    linarith
  have hYL : L ≤ m.im := hLc.trans hYlo
  have hY1 : 1 ≤ m.im := (le_max_left _ _).trans hYL
  have hY0 : 0 < m.im := by linarith
  have hΔle : Cs * m.im ^ (-(0.15 : ℝ)) ≤ min 1 cg / 8 := by
    have hK : (8 * Cs / min 1 cg) ^ (1 / (0.15 : ℝ)) ≤ m.im := (le_max_right _ _).trans hYL
    have h1 : 8 * Cs / min 1 cg ≤ m.im ^ (0.15 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hK (by norm_num : (0 : ℝ) ≤ 0.15)
      rwa [← Real.rpow_mul (by positivity), show (1 / (0.15 : ℝ)) * 0.15 = 1 by norm_num,
        Real.rpow_one] at this
    rw [Real.rpow_neg hY0.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hmc] at h1
    linarith
  -- the base is large
  have hB1 : 1 ≤ B₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hB0𝔟 : B₀ ≤ 𝔟 :=
    (Real.rpow_le_rpow_iff (by linarith) h𝔟.le (by linarith)).1 (h𝔪B.trans h𝔪𝔟)
  have h𝔟1 : 1 ≤ 𝔟 := hB1.trans hB0𝔟
  have hu : max 1 u₀ ≤ Real.log 𝔟 :=
    (Real.le_log_iff_exp_le h𝔟).2 ((le_trans (le_max_left _ _) (le_max_right _ _)).trans hB0𝔟)
  have hlog𝔟 : 1 ≤ Real.log 𝔟 := (le_max_left _ _).trans hu
  have hlogA : Real.log 𝔪 ≤ Ab * Real.log 𝔟 := by
    have := Real.log_le_log h𝔪0 h𝔪𝔟
    rwa [Real.log_rpow h𝔟] at this
  have hlog𝔟𝔪 : Real.log 𝔟 ≤ 2 * Real.log 𝔪 := by
    have h1 := Real.log_le_log h𝔟 h𝔟𝔪
    rw [Real.log_mul (by norm_num) h𝔪0.ne'] at h1
    have := Real.log_two_lt_d9
    linarith
  have hTm : g.time (Fin.last n) ≤ 1 * Real.log 𝔪 := by linarith
  have hsT : ∀ j, gridTime g j ≤ 1 * Real.log 𝔪 := fun j => (sp_time_le g j).trans hTm
  have hloglog : 3 * Real.log m.im ≤ (1e-10 : ℝ) * Real.log 𝔟 / 4 :=
    sp_loglog (by linarith) hY1 (hYhi.trans hlogA) hlog𝔟 (hu₀ _ ((le_max_right _ _).trans hu))
  have hBsm : Bs * Real.log 𝔪 ≤ 𝔪 ^ (1 / 2 : ℝ) := by
    have h := hx₁ 𝔪 h𝔪x
    have h' : Real.log 𝔪 ≤ (1 + Real.log 𝔪) ^ 2 := by
      have := sq_nonneg (Real.log 𝔪)
      have e : (1 + Real.log 𝔪) ^ 2 = 1 + 2 * Real.log 𝔪 + Real.log 𝔪 ^ 2 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_left h' hBs.le]
  have h5 : 5 ≤ 𝔟 ^ ((1e-10 : ℝ) / 80) := by
    have h := hb₂ 𝔟 ((le_trans (le_max_right _ _) (le_max_left _ _)).trans hB0𝔟)
    have h' : 1 ≤ (1 + Real.log 𝔟) ^ 2 := by
      have := sq_nonneg (Real.log 𝔟)
      have e : (1 + Real.log 𝔟) ^ 2 = 1 + 2 * Real.log 𝔟 + Real.log 𝔟 ^ 2 := by ring
      linarith
    linarith [mul_le_mul_of_nonneg_left h' (by norm_num : (0 : ℝ) ≤ 5)]
  have h3 := hb₁ 𝔟 ((le_trans (le_max_left _ _) (le_max_left _ _)).trans hB0𝔟)
  have hcard : (Fintype.card (Site l) : ℝ) ≤ 𝔪 ^ (2 * CL) := by
    have e : (Fintype.card (Site l) : ℝ) = (l : ℝ) ^ 2 := by
      simp [Fintype.card_prod, ZMod.card, sq]
    rw [e, mul_comm, Real.rpow_mul h𝔪0.le, Real.rpow_two]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hlC 2
  have h𝔟1' : 1 < 𝔟 := by
    by_contra h
    push Not at h
    have := Real.log_nonpos h𝔟.le h
    linarith
  -- the stopping index
  set Δ : ℝ := Cs * m.im ^ (-(0.15 : ℝ)) with hΔ
  obtain ⟨hstop, hstopN⟩ := lateNodeStop_isStopIdx (l := l) (Ωs := Ωs) E 𝔪 ρ Δ Bs m g
  set τ' : GridSpace (Site l) n Ωs → ℕ := lateNodeStop E 𝔪 ρ Δ Bs m g with hτ'
  have hLate : ∀ ω j, j < min (τ' ω) n → LateNode E 𝔪 ρ Δ Bs m g ω j := fun ω j hj =>
    (hstopN ω).1 j (lt_of_lt_of_le hj (min_le_left _ _))
  set s₂ : ℝ := (1e-10 : ℝ) * Real.log 𝔟 / 2 with hs₂
  have hMj := fun j => hMs 𝔪 h𝔪2 l hl hlC E hE m hm hgap n Ωs g hTm j
  have hobsK : (fun d : RespData l => (offConstInv d.Lap).map fun r => (r : ℂ)) ∈
      comparisonNode_obs (l := l) := by
    simp [comparisonNode_obs]
  have hbranch : ∀ (ω : GridSpace (Site l) n Ωs) j, comparisonStep_good E 𝔪 cg ρ m g ω j →
      BranchState E (1 / 𝔪) m.im (2 * CL + 10) (4 / min 1 cg) 𝔪
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)
        {q | ‖q.1 - gridX g (1 / 𝔪) j ω‖ + |q.2 - gridTime g j| <
          1 / (1000 * (4 / min 1 cg)) * ((l : ℝ) ^ 2) ^ (-18 : ℝ) * ρ}
        (gridX g (1 / 𝔪) j ω, gridTime g j) ∧
      (contStep E (1 / 𝔪) ρ (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0 = (rootPath E (1 / 𝔪) ρ m g ω j).getD 0 :=
    fun ω j hgood => by
      obtain ⟨h1, h2, -⟩ := hBr 𝔪 h𝔪3 l hl hlC E hE m hm hgap
        (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
        (sp_time_nonneg g j) (hsT j) hgood.2
      exact ⟨h1, h2⟩
  -- the constants of a node
  set εf : GridSpace (Site l) n Ωs → ℕ → ℝ := fun ω j => (clData E (1 / 𝔪) m.im
    (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).J 0 /
      (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) j ω, gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).m with hεf
  have hγ0 : (0 : ℝ) < 1 / 𝔪 := by positivity
  have hφ0 : 0 ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by positivity
  have hm12 : 𝔪 ^ (-(1 / 2 : ℝ)) ≤ 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
    have h2m : 𝔟 ≤ 𝔪 ^ (2 : ℝ) := by
      rw [Real.rpow_two, sq]
      exact h𝔟𝔪.trans (mul_le_mul_of_nonneg_right h𝔪2' h𝔪0.le)
    have h1 := Real.rpow_le_rpow_of_nonpos h𝔟 h2m (by norm_num : -((1e-10 : ℝ) / 30) ≤ 0)
    rw [← Real.rpow_mul h𝔪0.le] at h1
    refine le_trans ?_ h1
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hgen : ∀ k e W Δs : ℝ, 0 ≤ k → k ≤ Ct → 0 ≤ e → e ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) →
      0 ≤ W → 0 ≤ Δs →
      k * e * W * Δs ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * W * Δs := by
    intro k e W Δs hk hkC he heφ hW hΔs
    have h1 : k * e ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) := mul_le_mul hkC heφ he (by linarith)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hW) hΔs
  have hnodeε : ∀ ω j, j < min (τ' ω) n → s₂ ≤ gridTime g j →
      comparisonStep_good E 𝔪 cg ρ m g ω j ∧ 0 ≤ εf ω j ∧
      εf ω j ^ (2 / 3 : ℝ) + εf ω j ≤ 2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)) := by
    intro ω j hj hc
    have hgood := sp_node h𝔪0 hcg hm hgap hΔle g ω j (hLate ω j hj)
    have hεb := (hLate ω j hj).2.2.2.2
    have hs3 : 3 * Real.log m.im ≤ gridTime g j := by
      have : 0 ≤ (1e-10 : ℝ) * Real.log 𝔟 := by positivity
      linarith
    have hεs := sp_eps_small hBs hY1 hYhi h𝔪2' h𝔟1 h𝔟𝔪 hc hloglog hBsm h5 (hεb hs3)
    have hε0 := sp_eps_nonneg (E := E) hγ0.le hY0.le
      (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)
    exact ⟨hgood, hε0, sp_b2 hε0 h𝔟1 hεs⟩
  -- the normalized inverse at a node
  have hnodeK : ∀ r ω j, j < min (τ' ω) n → s₂ ≤ gridTime g j → ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(startProb_BK E 𝔪 cg ρ s₂ r m g j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((startProb_BK E 𝔪 cg ρ s₂ r m g j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) := by
    intro r ω j hj hc w
    obtain ⟨-, hε0, hεb⟩ := hnodeε ω j hj hc
    obtain ⟨hv0, -⟩ := sp_stepVar g hγ0.le j
    have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (sp_time_mono g (Nat.le_succ j))
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    by_cases hr : gridTime g j ≤ r
    · have hr0 : 0 ≤ r := (sp_time_nonneg g j).trans hr
      obtain ⟨h1, h2, h3, h4⟩ := refU_facts 𝔪 h𝔪0 l E m cg Cg hcg hm hgap r hr0
      obtain ⟨hWT, hWW⟩ := sp_invRoot h1 h2 h3 h4
      set W := cfc (fun t : ℝ => (Real.sqrt t)⁻¹) (refU (clData E (1 / 𝔪) m.im
        ((0 : Site l → ℝ), 0) (fun _ => m)).Lap ((clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0)
          (fun _ => m)).β / (clData E (1 / 𝔪) m.im ((0 : Site l → ℝ), 0) (fun _ => m)).m) r)
        with hWdef
      set BK' : Site l → Matrix (Site l) (Site l) ℝ := fun y => W *
        (comparisonStep_linProc E 𝔪 cg ρ m g (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
          j y ω).map Complex.re * W with hBK'
      have hB : LoewnerLe (g.stepVarN (1 / 𝔪) j • ∑ y, BK' y * BK' y)
          ((C₂ * (gridTime g (j + 1) - gridTime g j) * (εf ω j ^ (2 / 3 : ℝ) + εf ω j +
            𝔪 ^ (-(1 / 2 : ℝ)))) • offConst) :=
        (hPc 𝔪 h𝔪1 l hl hlC E hE m hm hgap n Ωs g hTm ω j).2.2.2.2 r hr W hWT hWW
      have hsym : ∀ y, (BK' y)ᵀ = BK' y := fun y => by
        simp only [hBK', transpose_mul, hWT, (sp_K_real E 𝔪 cg ρ m g j y ω).2, Matrix.mul_assoc]
      have eB : ∀ y, startProb_BK E 𝔪 cg ρ s₂ r m g j y ω = (BK' y).map Complex.ofReal := by
        intro y
        unfold startProb_BK
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc, hr⟩)]
        simp only [hBK', sp_ofReal_mul, (sp_K_real E 𝔪 cg ρ m g j y ω).1]
        rfl
      have eH : ∀ y, (startProb_BK E 𝔪 cg ρ s₂ r m g j y ω)ᴴ =
          startProb_BK E 𝔪 cg ρ s₂ r m g j y ω :=
        fun y => by rw [eB, sp_ofReal_ct, hsym]
      have hm0 : 0 ≤ 𝔪 ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
      have hK' : 0 ≤ C₂ * (gridTime g (j + 1) - gridTime g j) * (εf ω j ^ (2 / 3 : ℝ) + εf ω j +
          𝔪 ^ (-(1 / 2 : ℝ))) := by
        have : 0 ≤ εf ω j ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε0 _
        positivity
      have hbr := sp_realBracket BK' hsym hK' hB w
      have hfin : g.stepVarN (1 / 𝔪) j *
          ∑ y, ∑ p, ‖(startProb_BK E 𝔪 cg ρ s₂ r m g j y ω *ᵥ w) p‖ ^ 2 ≤
          Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
            (gridTime g (j + 1) - gridTime g j) := by
        simp only [eB]
        refine hbr.trans ?_
        have hb0 : 0 ≤ εf ω j ^ (2 / 3 : ℝ) := Real.rpow_nonneg hε0 _
        have hg := hgen (2 * C₂) ((εf ω j ^ (2 / 3 : ℝ) + εf ω j + 𝔪 ^ (-(1 / 2 : ℝ))) / 2)
          (∑ p, ‖w p‖ ^ 2) (gridTime g (j + 1) - gridTime g j) (by positivity)
          (by have : (0 : ℝ) ≤ 4 ^ jmax * K₀ := by positivity
              linarith) (by positivity) (by linarith) hW0 hΔs
        have e : 2 * C₂ * ((εf ω j ^ (2 / 3 : ℝ) + εf ω j + 𝔪 ^ (-(1 / 2 : ℝ))) / 2) *
            (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) =
            C₂ * (gridTime g (j + 1) - gridTime g j) * (εf ω j ^ (2 / 3 : ℝ) + εf ω j +
              𝔪 ^ (-(1 / 2 : ℝ))) * ∑ p, ‖w p‖ ^ 2 := by ring
        linarith
      refine ⟨hfin, ?_⟩
      simp only [eH]
      exact hfin
    · have e0 : ∀ y, startProb_BK E 𝔪 cg ρ s₂ r m g j y ω = 0 := fun y => by
        unfold startProb_BK
        exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hr h.2)
      have hR : 0 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
        (gridTime g (j + 1) - gridTime g j) := by
        positivity
      simp only [e0, conjTranspose_zero, Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
      exact ⟨hR, hR⟩
  -- the analytic powers at a node
  have hnodeP : ∀ k, k < jmax → ∀ ω j, j < min (τ' ω) n → s₂ ≤ gridTime g j →
      ∀ w : Site l → ℂ,
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) ∧
      g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖((startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω)ᴴ *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) := by
    intro k hk ω j hj hc w
    obtain ⟨hgood, hε0, hεb⟩ := hnodeε ω j hj hc
    obtain ⟨-, hvle⟩ := sp_stepVar g hγ0.le j
    have hΔs : 0 ≤ gridTime g (j + 1) - gridTime g j :=
      sub_nonneg.2 (sp_time_mono g (Nat.le_succ j))
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    obtain ⟨hst, hνp⟩ := hbranch ω j hgood
    obtain ⟨-, hb⟩ := hPow l E (1 / 𝔪) m.im 𝔪 _ _ _ hst k
    set D : Site l → Site l → ℂ := fun y a => fderiv ℝ (fun Z => ((clData E (1 / 𝔪) m.im
      (Z, gridTime g j) (localRoot E (1 / 𝔪) ρ (gridTime g j)
        ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) Z)).Qd ^ k *ᵥ fun _ => (1 : ℂ)) a)
      (gridX g (1 / 𝔪) j ω) (Pi.single y 1) with hD
    have eB : ∀ y, startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω = diagonal (D y) := fun y => by
      unfold startProb_Bpow
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hgood, hc⟩)]
      exact sp_fderiv_diag _ _ _
    have e : branchCl E (1 / 𝔪) m.im
        (fun q => (contStep E (1 / 𝔪) ρ q ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0)).getD 0)
        (gridX g (1 / 𝔪) j ω, gridTime g j) = clData E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) j ω, gridTime g j) ((rootPath E (1 / 𝔪) ρ m g ω j).getD 0) := by
      simp only [branchCl]
      rw [hνp]
    have hDb : ∀ p, remVar (1 / 𝔪) (gridTime g j) * ∑ y, ‖D y p‖ ^ 2 ≤
        4 ^ k * (K₀ * (εf ω j ^ (2 / 3 : ℝ) + εf ω j)) := fun p => by
      have h := hb p
      rw [e] at h
      exact h
    have hP := sp_powBound D hvle hΔs hDb w
    have h4 : (4 : ℝ) ^ k * K₀ ≤ Ct := by
      have : (4 : ℝ) ^ k ≤ 4 ^ jmax := pow_le_pow_right₀ (by norm_num) hk.le
      have := mul_le_mul_of_nonneg_right this hK₀.le
      linarith
    have hb0 : 0 ≤ εf ω j ^ (2 / 3 : ℝ) + εf ω j := add_nonneg (Real.rpow_nonneg hε0 _) hε0
    have hg := hgen (4 ^ k * K₀) (εf ω j ^ (2 / 3 : ℝ) + εf ω j) (∑ p, ‖w p‖ ^ 2)
      (gridTime g (j + 1) - gridTime g j) (by positivity) h4 hb0 hεb hW0 hΔs
    have hfin : g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖(startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 ≤
        Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) := by
      have e3 : ∀ y, ∑ p, ‖(startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 =
          ∑ p, ‖(diagonal (D y) *ᵥ w) p‖ ^ 2 := fun y => by rw [eB y]
      rw [Finset.sum_congr rfl fun y _ => e3 y]
      have e2 : 4 ^ k * (K₀ * (εf ω j ^ (2 / 3 : ℝ) + εf ω j)) * (∑ p, ‖w p‖ ^ 2) *
          (gridTime g (j + 1) - gridTime g j) = 4 ^ k * K₀ * (εf ω j ^ (2 / 3 : ℝ) + εf ω j) *
            (∑ p, ‖w p‖ ^ 2) * (gridTime g (j + 1) - gridTime g j) := by ring
      exact (hP.trans_eq e2).trans hg
    refine ⟨hfin, ?_⟩
    have e2 : ∀ y, ∑ p, ‖((startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω)ᴴ *ᵥ w) p‖ ^ 2 =
        ∑ p, ‖(startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω *ᵥ w) p‖ ^ 2 := fun y =>
      sp_diag_adj (fun a b hab => by rw [eB y]; exact diagonal_apply_ne _ hab) w
    simp only [e2]
    exact hfin
  have hσ0 : 0 < Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) := by
    have : 0 < 𝔟 ^ (-((1e-10 : ℝ) / 30)) := Real.rpow_pos_of_pos h𝔟 _
    have : 0 < Real.log 𝔟 := lt_of_lt_of_le one_pos hlog𝔟
    positivity
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ,
      σ = Real.sqrt (Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30)))) :=
    ⟨_, rfl⟩
  have hσ : 0 < σ := hσdef ▸ Real.sqrt_pos.2 hσ0
  have hσ2 : σ ^ 2 = Ct * ((1e-10 : ℝ) * Real.log 𝔟) * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) := by
    rw [hσdef]
    exact Real.sq_sqrt hσ0.le
  have hcap : ∀ (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      (∀ j y ω, ¬ s₂ ≤ gridTime g j → B j y ω = 0) →
      (∀ ω j, j < min (τ' ω) n → s₂ ≤ gridTime g j → ∀ w : Site l → ℂ,
        g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤
          Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) *
            (gridTime g (j + 1) - gridTime g j)) →
      ∀ ω (w : Site l → ℂ), ∑ j ∈ Finset.range (min (τ' ω) n), g.stepVarN (1 / 𝔪) j *
        ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2 ≤ σ ^ 2 * ∑ p, ‖w p‖ ^ 2 := by
    intro B hB0 hB ω w
    have hW0 : 0 ≤ ∑ p, ‖w p‖ ^ 2 := Finset.sum_nonneg fun p _ => sq_nonneg _
    have hK : 0 ≤ Ct * (2 * 𝔟 ^ (-((1e-10 : ℝ) / 30))) * (∑ p, ‖w p‖ ^ 2) := by positivity
    have h := sp_cap_sum g (fun j => g.stepVarN (1 / 𝔪) j * ∑ y, ∑ p, ‖(B j y ω *ᵥ w) p‖ ^ 2)
      (τ' ω) hK hT fun j hj => by
        by_cases hc : s₂ ≤ gridTime g j
        · exact hB ω j hj hc w
        · simp only [hB0 j _ ω hc, Matrix.zero_mulVec, Pi.zero_apply, norm_zero, ne_eq,
            OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
          exact mul_nonneg hK (sub_nonneg.2 (sp_time_mono g (Nat.le_succ j)))
    rw [hσ2]
    linarith
  have hadj : ∀ (B : ℕ → Site l → GridSpace (Site l) n Ωs → Matrix (Site l) (Site l) ℂ),
      (∀ j y ω, ¬ s₂ ≤ gridTime g j → B j y ω = 0) →
      ∀ j y ω, ¬ s₂ ≤ gridTime g j → (B j y ω)ᴴ = 0 := fun B hB j y ω hc => by
    rw [hB j y ω hc, conjTranspose_zero]
  have hK0 : ∀ (r : ℝ) (j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs),
      ¬ s₂ ≤ gridTime g j → startProb_BK E 𝔪 cg ρ s₂ r m g j y ω = 0 :=
    fun r j y ω hc => by
      unfold startProb_BK
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hc h.1)
  have hP0 : ∀ (k j : ℕ) (y : Site l) (ω : GridSpace (Site l) n Ωs),
      ¬ s₂ ≤ gridTime g j → startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω = 0 :=
    fun k j y ω hc => by
      unfold startProb_Bpow
      exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hc h.2)
  let tol : ℝ := 𝔟 ^ (-((1e-10 : ℝ) / 100))
  have htol : tol = 𝔟 ^ (-((1e-10 : ℝ) / 100)) := rfl
  have hr0 : 0 ≤ tol := Real.rpow_nonneg h𝔟.le _
  let EvK : ℝ → Set (GridSpace (Site l) n Ωs) := fun r => {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧
    k₂ ≤ min (τ' ω) n ∧ tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂,
      ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • startProb_BK E 𝔪 cg ρ s₂ r m g i y ω)}
  let EvP : ℕ → Set (GridSpace (Site l) n Ωs) := fun k => {ω | ∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧
    k₂ ≤ min (τ' ω) n ∧ tol ≤ opNorm (∑ i ∈ Finset.Ico k₁ k₂,
      ((Real.sqrt (g.stepVarN (1 / 𝔪) i) : ℝ) : ℂ) •
        ∑ y, ((drawAt ω i y : ℝ) : ℂ) • startProb_Bpow E 𝔪 cg ρ s₂ m g k i y ω)}
  have tK : ∀ r, (gridMeasure P).real (EvK r) ≤
      2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := fun r =>
    latePrim_test P g hγ0 hσ hr0 (fun j y ω => startProb_BK E 𝔪 cg ρ s₂ r m g j y ω)
      (fun j y => sp_BK_meas E 𝔪 cg ρ s₂ r m g j y (((hMj j).2 _ hobsK).1 y)) τ' hstop
      (hcap _ (hK0 r) fun ω j hj hc w => (hnodeK r ω j hj hc w).1)
      (hcap _ (hadj _ (hK0 r)) fun ω j hj hc w => (hnodeK r ω j hj hc w).2)
  have tP : ∀ k, k < jmax → (gridMeasure P).real (EvP k) ≤
      2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := fun k hk =>
    latePrim_test P g hγ0 hσ hr0 (fun j y ω => startProb_Bpow E 𝔪 cg ρ s₂ m g k j y ω)
      (fun j y => sp_Bpow_meas E 𝔪 cg ρ s₂ m g k j y (hMj j).1 fun ω hgood a =>
        (hPow l E (1 / 𝔪) m.im 𝔪 _ _ _ (hbranch ω j hgood).1 k).1 a) τ' hstop
      (hcap _ (hP0 k) fun ω j hj hc w => (hnodeP k hk ω j hj hc w).1)
      (hcap _ (hadj _ (hP0 k)) fun ω j hj hc w => (hnodeP k hk ω j hj hc w).2)
  -- the failure event lies in the union of the test events
  let s₀ : ℝ := dExp * Real.log 𝔟
  have hs₀ : s₀ = dExp * Real.log 𝔟 := rfl
  have hdE : dExp = (1e-10 : ℝ) := rfl
  have hs₀0 : 0 ≤ s₀ := by
    rw [hs₀, hdE]
    positivity
  have hs₀₂ : s₀ / 2 = s₂ := by rw [hs₀, hs₂, hdE]
  let Rset : Finset ℝ := insert s₀ ((Finset.range (⌊s₀⌋₊ + 1)).image fun q : ℕ => (q : ℝ))
  have hsub : ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 ρ Ca Cs Bs m g \ startTests E 𝔪 𝔟 ρ jmax m g ⊆
      (⋃ r ∈ Rset, EvK r) ∪ ⋃ k ∈ Finset.Ico 1 jmax, EvP k := by
    rintro ω ⟨hG, hnS⟩
    by_contra hU
    apply hnS
    have hall : ∀ k, k ≤ n → LateNode E 𝔪 ρ Δ Bs m g ω k := fun k hk => by
      obtain ⟨a, b, -, -, c, d, -, e⟩ := hG.1.1 k hk
      exact ⟨a, b, c, d, fun hs => (e hs).1⟩
    have hτn : min (τ' ω) n = n := by
      rw [(hstopN ω).2 hall]
      omega
    have hgC : ∀ i, i ≤ n → comparisonStep_good E 𝔪 cg ρ m g ω i := fun i hi =>
      sp_node h𝔪0 hcg hm hgap hΔle g ω i (hall i hi)
    have hgR : ∀ i, i ≤ n → s₂ ≤ gridTime g i → (rootPath E (1 / 𝔪) ρ m g ω i).isSome ∧
        opNorm (analyticQ (clData E (1 / 𝔪) m.im (gridX g (1 / 𝔪) i ω, gridTime g i)
          ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)).G (clData E (1 / 𝔪) m.im
            (gridX g (1 / 𝔪) i ω, gridTime g i) ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0)).β) < 1 :=
      fun i hi hs => by
        obtain ⟨T, R, e, -, -, -, -, -, -, he0, he⟩ := hG.2.1 i hi hs
        refine ⟨(hall i hi).1, ?_⟩
        have : 𝔟 ^ (-((1e-10 : ℝ) / 4000)) < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg h𝔟1' (by norm_num)
        exact lt_of_le_of_lt (le_trans (le_add_of_nonneg_left he0) he) this
    have hwin : ∀ k₁ k₂ i, k₂ ≤ n → s₀ / 2 ≤ gridTime g k₁ → i ∈ Finset.Ico k₁ k₂ →
        i ≤ n ∧ s₂ ≤ gridTime g i := fun k₁ k₂ i h2n hs1 hi => by
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      exact ⟨by omega, hs₀₂ ▸ hs1.trans (sp_time_mono g hi1)⟩
    refine ⟨fun r hr k₁ k₂ h12 h2n hs1 hr1 hr2 => ?_, fun j hj1 hj2 k₁ k₂ h12 h2n hs1 => ?_⟩
    · by_contra hlt
      push Not at hlt
      apply hU
      refine Or.inl (Set.mem_biUnion (x := r) ?_ ⟨k₁, k₂, h12, by rw [hτn]; exact h2n,
        hlt.le.trans_eq (congrArg opNorm ?_)⟩)
      · rcases hr with h | ⟨⟨q, hq⟩, hq1, hq2⟩
        · rw [h]
          exact Finset.mem_insert_self _ _
        · have hq0 : 0 ≤ q := by
            have : (0 : ℝ) ≤ q := by
              rw [← hq]
              linarith
            exact_mod_cast this
          have e : ((q.toNat : ℕ) : ℝ) = r := by
            rw [hq]
            exact_mod_cast Int.toNat_of_nonneg hq0
          refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨q.toNat, Finset.mem_range.2 ?_, e⟩)
          exact Nat.lt_succ_of_le (Nat.le_floor (by rw [e]; exact hq2))
      · unfold regPrimitive
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨hin, hsi⟩ := hwin k₁ k₂ i h2n hs1 hi
        have hir : gridTime g i ≤ r :=
          (sp_time_mono g (Finset.mem_Ico.1 hi).2.le).trans hr2
        obtain ⟨-, hX⟩ := hCp 𝔪 h𝔪5 l hl hlC E hE m hm hgap (gridX g (1 / 𝔪) i ω, gridTime g i)
          ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) (sp_time_nonneg g i) (hsT i) (hgC i hin).2
        have hcW : 0 < 1 / C₃ * ((l : ℝ) ^ 2) ^ (-A₃) := by
          have : (0 : ℝ) < (l : ℝ) ^ 2 := by
            have : (0 : ℝ) < l := by
              have := pow_pos h𝔪0 4
              linarith
            positivity
          have : 0 < C₃ := by linarith
          positivity
        have hFd : ∀ a b, DifferentiableAt ℝ (fun Z => comparisonNode_fn E (1 / 𝔪) m.im ρ
            (fun d => (offConstInv d.Lap).map fun r => (r : ℂ))
              ((rootPath E (1 / 𝔪) ρ m g ω i).getD 0) (Z, gridTime g i) a b)
            (gridX g (1 / 𝔪) i ω) := fun a b =>
          sp_open_diff hcW (hX _ hobsK a b).1
        congr 1
        refine Finset.sum_congr rfl fun y _ => ?_
        congr 1
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hgR i hin hsi))]
        refine (sp_fderiv_sandwich (startProb_Uh E 𝔪 m r) (startProb_Uh E 𝔪 m r) _ _ _ hFd).trans ?_
        unfold startProb_BK
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hsi, hir⟩)]
        unfold comparisonStep_linProc
        rw [ite_eq_left_of_eq_true _ _ (eq_true (hgC i hin))]
        rfl
    · by_contra hlt
      push Not at hlt
      apply hU
      refine Or.inr (Set.mem_biUnion (x := j) (Finset.mem_Ico.2 ⟨hj1, hj2⟩)
        ⟨k₁, k₂, h12, by rw [hτn]; exact h2n, hlt.le.trans_eq (congrArg opNorm ?_)⟩)
      unfold regPrimitive
      refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨hin, hsi⟩ := hwin k₁ k₂ i h2n hs1 hi
      congr 1
      refine Finset.sum_congr rfl fun y _ => ?_
      congr 1
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hgR i hin hsi))]
      unfold startProb_Bpow
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hgC i hin, hsi⟩)]
  -- the union bound
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  let X : ℝ := 2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2))
  have hX : X = 2 * Fintype.card (Site l) * Real.exp (-tol ^ 2 / (8 * σ ^ 2)) := rfl
  have hU1 := measureReal_biUnion_finset_le (μ := gridMeasure P) Rset EvK
  have hU2 := measureReal_biUnion_finset_le (μ := gridMeasure P) (Finset.Ico 1 jmax) EvP
  have hS1 : ∑ r ∈ Rset, (gridMeasure P).real (EvK r) ≤ Rset.card * X := by
    calc ∑ r ∈ Rset, (gridMeasure P).real (EvK r) ≤ ∑ _r ∈ Rset, X :=
          Finset.sum_le_sum fun r _ => tK r
      _ = Rset.card * X := by rw [Finset.sum_const, nsmul_eq_mul]
  have hS2 : ∑ k ∈ Finset.Ico 1 jmax, (gridMeasure P).real (EvP k) ≤
      (Finset.Ico 1 jmax).card * X := by
    calc ∑ k ∈ Finset.Ico 1 jmax, (gridMeasure P).real (EvP k) ≤
          ∑ _k ∈ Finset.Ico 1 jmax, X :=
          Finset.sum_le_sum fun k hk => tP k (Finset.mem_Ico.1 hk).2
      _ = (Finset.Ico 1 jmax).card * X := by rw [Finset.sum_const, nsmul_eq_mul]
  have hN : (Rset.card : ℝ) + (Finset.Ico 1 jmax).card ≤ 3 * 𝔪 := by
    have h1 : (Rset.card : ℝ) ≤ s₀ + 2 := by
      have hc1 := Finset.card_insert_le s₀
        ((Finset.range (⌊s₀⌋₊ + 1)).image fun q : ℕ => (q : ℝ))
      have hc2 := Finset.card_image_le (s := Finset.range (⌊s₀⌋₊ + 1)) (f := fun q : ℕ => (q : ℝ))
      rw [Finset.card_range] at hc2
      have h3 : (⌊s₀⌋₊ : ℝ) ≤ s₀ := Nat.floor_le hs₀0
      have : (Rset.card : ℝ) ≤ ⌊s₀⌋₊ + 1 + 1 := by
        exact_mod_cast hc1.trans (Nat.add_le_add_right hc2 1)
      linarith
    have h2 : ((Finset.Ico 1 jmax).card : ℝ) ≤ jmax := by
      rw [Nat.card_Ico]
      exact_mod_cast Nat.sub_le _ _
    have h3 : s₀ ≤ 2 * 𝔪 := by
      have h4 : Real.log 𝔪 ≤ 𝔪 - 1 := Real.log_le_sub_one_of_pos h𝔪0
      have h5 : s₀ ≤ Real.log 𝔟 := by
        rw [hs₀, hdE]
        linarith
      linarith
    linarith
  have hcN : ((Rset.card : ℝ) + (Finset.Ico 1 jmax).card) * Fintype.card (Site l) / 3 ≤
      𝔪 ^ (2 * (CL + 1 / 2)) := by
    rw [show 2 * (CL + 1 / 2) = 2 * CL + 1 by ring, Real.rpow_add h𝔪0, Real.rpow_one]
    have := mul_le_mul hN hcard (Nat.cast_nonneg _) (by positivity)
    rw [div_le_iff₀ (by norm_num)]
    linarith
  have hfin := sp_final h𝔪0 h𝔟 hlog𝔟 hCt0 (by linarith) (by linarith) hlogA hcN h3
  rw [← hσ2] at hfin
  have hX0 : 0 ≤ X := by positivity
  have hmono := measureReal_mono (μ := gridMeasure P) hsub
  have hun := measureReal_union_le (μ := gridMeasure P) (⋃ r ∈ Rset, EvK r)
    (⋃ k ∈ Finset.Ico 1 jmax, EvP k)
  have e : ((Rset.card : ℝ) + (Finset.Ico 1 jmax).card) * X =
      3 * (2 * (((Rset.card : ℝ) + (Finset.Ico 1 jmax).card) * Fintype.card (Site l) / 3) *
        Real.exp (-tol ^ 2 / (8 * σ ^ 2))) := by
    rw [hX]
    ring
  rw [htol] at e
  linarith

/-! ### The probability of the start tests -/

/-- The start tests and the successful history of §13 have probability `≥ 1 − 2𝔪^{−D_*}`
(quantifier order of `cl_out'`, `j_max` after `a_ρ`). -/
theorem startTests_prob (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    ∃ Ca Bs : ℝ, 0 < Ca ∧ 0 < Bs ∧
    ∀ CL DS Ab aρ : ℝ, 4 ≤ CL → 0 < DS → 1 ≤ Ab → 19 ≤ aρ → ∀ jmax : ℕ,
    ∃ Cs Ag 𝔪₀ : ℝ, 0 < Cs ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], 𝔪 ^ 4 ≤ (l : ℝ) → (l : ℝ) ≤ 𝔪 ^ CL →
    ∀ E : ℝ, |E| ≤ 𝔪 ^ (-aE) → ∀ m : ℂ, FreeRoot l E (1 / 𝔪) m → FreeGapRange l 𝔪 E cg Cg →
    ∀ (n : ℕ) (Ωs : Fin (n + 1) → Type) [∀ k, MeasurableSpace (Ωs k)]
      (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)] (g : GridNodes n),
    g.time (Fin.last n) ≤ (1e-10 : ℝ) * Real.log 𝔟 → g.MeshCond ((l : ℝ) ^ 2) Ag →
    1 - 2 * 𝔪 ^ (-DS) ≤ (gridMeasure P).real
      (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g ∩
        startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g) := by
  obtain ⟨Ca, Bs, hCa, hBs, hout⟩ := cl_out' aE cg Cg haE hcg hCg
  refine ⟨Ca, Bs, hCa, hBs, fun CL DS Ab aρ hCL hDS hAb haρ jmax => ?_⟩
  obtain ⟨Cs, Ag, 𝔪₁, hCs, h1⟩ := hout CL DS Ab aρ hCL hDS hAb haρ
  obtain ⟨𝔪₂, h2⟩ := sp_fail aE cg Cg haE hcg Ca Cs Bs CL DS Ab aρ hCs hBs hCL hDS hAb haρ jmax
  refine ⟨Cs, Ag, max (max 𝔪₁ 𝔪₂) 1, hCs, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟𝔪 h𝔪𝔟 l _ hl hlC E hE m hm hgapR n Ωs _ P _ g hT hmesh
  have h𝔪₁ : 𝔪₁ ≤ 𝔪 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) h𝔪
  have h𝔪₂ : 𝔪₂ ≤ 𝔪 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := le_trans (le_max_right _ _) h𝔪
  have h𝔪3 : 𝔪 ^ (1 / 3 : ℝ) ≤ 𝔪 := by
    have := Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num : (1 / 3 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hgap : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 h𝔪3 le_rfl m hm
  have hA := h1 𝔪 𝔟 h𝔪₁ h𝔟 h𝔟𝔪 h𝔪𝔟 l hl hlC E hE m hm hgapR n Ωs P g hT hmesh
  have hB := h2 𝔪 𝔟 h𝔪₂ h𝔟 h𝔟𝔪 h𝔪𝔟 l hl hlC E hE m hm hgap n Ωs P g hT
  have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
  have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
    unfold gridMeasure; infer_instance
  have hsplit := measureReal_union_le (μ := gridMeasure P)
    (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g ∩
      startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g)
    (ClGood' (l := l) (Ωs := Ωs) E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) Ca Cs Bs m g \
      startTests E 𝔪 𝔟 (((l : ℝ) ^ 2) ^ (-aρ)) jmax m g)
  rw [Set.inter_union_sdiff] at hsplit
  linarith

end Anderson2D.Stage
