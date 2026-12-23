module

public import Anderson2D.Source.First
public import Anderson2D.Source.Run
public import Anderson2D.Source.StageEst
public import Anderson2D.Source.PairJoin
public import Anderson2D.Source.FreeSource
public import Anderson2D.Stage.PropClosed
public import Anderson2D.PathWarm.PathInputs
public import Anderson2D.Regrade.CentralExport

/-!
# Proposition 12

Proposition 12 [pa:prop]: the source run on the ordinary history of Proposition 8 [wa:prop], with
the inputs of the propagation in the central window.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory
open Anderson2D Anderson2D.Flow Anderson2D.Grid Anderson2D.Evol Anderson2D.Free
open Anderson2D.Warm Anderson2D.CommonJump Anderson2D.Lists

noncomputable section

namespace Anderson2D.Stage

variable {l : ℕ} [NeZero l] {kk : ℕ}

/-! ### The potential test -/

section Potential

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

omit [NeZero l] in
/-- The potential at a node is measurable for the past at every later node. -/
private theorem prop12_past (g : GridNodes n) (γ : ℝ) {j k : ℕ} (hjk : j ≤ k) (x : Site l) :
    Measurable[gridPast k] (fun ω : GridSpace (Site l) n Ωs => gridX g γ j ω x) := by
  let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast k
  unfold gridX
  refine Finset.measurable_sum _ fun i _ => ?_
  split_ifs with h
  · have hi : Measurable (fun ω : GridSpace (Site l) n Ωs => ω.2.1 i) :=
      Measurable.of_comap_le
        (le_sup_of_le_right (le_iSup₂_of_le i (lt_of_lt_of_le h hjk) le_rfl))
    exact ((measurable_pi_apply x).comp hi).const_mul _
  · exact measurable_const

omit [NeZero l] [∀ k, MeasurableSpace (Ωs k)] in
/-- The potential is constant after the last node `n`. -/
private theorem prop12_gridX_min (g : GridNodes n) (γ : ℝ) (i : ℕ) (ω : GridSpace (Site l) n Ωs)
    (x : Site l) : gridX g γ i ω x = gridX g γ (min i n) ω x := by
  unfold gridX
  refine Finset.sum_congr rfl fun j _ => ?_
  have : (j : ℕ) < i ↔ (j : ℕ) < min i n := by
    have := j.isLt
    omega
  simp only [this]

end Potential

/-- The potential test: Gaussian increments of variance `≤ 1/𝔪` exceed `𝔪^{−.4}` with a
probability smaller than every power, given the past. -/
theorem potTest_fail (B₀ DS : ℝ) : ∃ 𝔪₀ : ℝ, ∀ 𝔪 : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (P : ∀ k, Measure (Ωs k)) [∀ k, IsProbabilityMeasure (P k)]
      (g : GridNodes n) (k : ℕ → ℕ), (l : ℝ) ≤ 𝔪 ^ (B₀ + 1) → StrictMono k →
    ∀ j, MeasurableSet[gridPast (k (j + 1))] (potTest (l := l) (Ωs := Ωs) 𝔪 g k j) ∧
      Return.JointFailureBound (gridMeasure P) (gridPast (k j))
        (potTest (l := l) (Ωs := Ωs) 𝔪 g k j)ᶜ (𝔪 ^ (-DS)) := by
  obtain ⟨𝔪₁, h⟩ := Regrade.centralExport_incr_tests B₀ DS
  refine ⟨max 𝔪₁ 1, ?_⟩
  intro 𝔪 h𝔪 l _ n Ωs _ P _ g k hl hk j
  have h𝔪0 : 0 < 𝔪 := one_pos.trans_le ((le_max_right _ _).trans h𝔪)
  have hp : 0 ≤ 𝔪 ^ (-(0.4 : ℝ)) := Real.rpow_nonneg h𝔪0.le _
  have hD : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg h𝔪0.le _
  have hkj : k j < k (j + 1) := hk (Nat.lt_succ_self j)
  constructor
  · have e : (potTest 𝔪 g k j : Set (GridSpace (Site l) n Ωs)) = ⋂ x : Site l,
        {ω | |gridX g (1 / 𝔪) (k (j + 1)) ω x - gridX g (1 / 𝔪) (k j) ω x| ≤
          𝔪 ^ (-(0.4 : ℝ))} := by
      ext ω
      simp [potTest]
    rw [e]
    let _ : MeasurableSpace (GridSpace (Site l) n Ωs) := gridPast (k (j + 1))
    exact MeasurableSet.iInter fun x => measurableSet_le (continuous_abs.measurable.comp
      ((prop12_past g (1 / 𝔪) le_rfl x).sub (prop12_past g (1 / 𝔪) hkj.le x))) measurable_const
  · rcases le_or_gt n (k j) with hn | hn
    · -- no draws are left after the last node
      have e : (potTest 𝔪 g k j : Set (GridSpace (Site l) n Ωs))ᶜ = ∅ := by
        rw [Set.compl_empty_iff, Set.eq_univ_iff_forall]
        intro ω x
        rw [prop12_gridX_min g _ (k (j + 1)), prop12_gridX_min g _ (k j), min_eq_right hn,
          min_eq_right (hn.trans hkj.le), sub_self, abs_zero]
        exact hp
      rw [e]
      intro A _
      simp
    · -- the stage cut at the last node
      obtain ⟨b, hb⟩ : ∃ b, b = min (k (j + 1)) n := ⟨_, rfl⟩
      have hjb : k j < b := hb ▸ lt_min hkj hn
      obtain ⟨k', hk'⟩ : ∃ k' : ℕ → ℕ, k' = fun i => k j + i * (b - k j) := ⟨_, rfl⟩
      have hk0 : k' 0 = k j := by simp [hk']
      have hk1 : k' 1 = b := by simp only [hk']; omega
      have hmono : StrictMono k' := by
        intro x y hxy
        simp only [hk']
        exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hxy (by omega)) _
      have h1 := ((h 𝔪 ((le_max_left _ _).trans h𝔪) l n Ωs P g k' 1 hmono
        (by rw [hk1, hb]; exact min_le_right _ _) hl fun _ => True).2 (fun _ _ => 0) trivial).2 0
        one_pos
      rw [hk0] at h1
      refine stb_jfb_mono ?_ (stb_jfb_le (div_le_self hD (by norm_num)) h1)
      refine Set.compl_subset_compl.2 fun ω hω x => ?_
      have h2 := hω b (by rw [hk0]; exact hjb.le) (by rw [zero_add, hk1]) x
      rwa [hk0, hb, ← prop12_gridX_min] at h2

/-! ### Real sizes -/

section Sizes

open Filter

/-- Powers of the logarithm against a power. -/
private theorem prop12_log (C : ℝ) (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ x : ℝ in atTop, C * (2 + Real.log x) ^ n ≤ x ^ a := by
  have h := (isLittleO_log_rpow_rpow_atTop (n : ℝ) ha).bound
    (c := (|C| * 2 ^ n + 1)⁻¹) (by positivity)
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_ge_atTop (0 : ℝ)]
    with x hx h2 h0
  have hl0 : 0 ≤ Real.log x := le_trans zero_le_two h2
  rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hl0 n),
    Real.norm_of_nonneg (Real.rpow_nonneg h0 _), inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  refine le_trans ?_ hx
  have h3 : (2 + Real.log x) ^ n ≤ 2 ^ n * Real.log x ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have h4 : C * (2 + Real.log x) ^ n ≤ |C| * (2 ^ n * Real.log x ^ n) :=
    mul_le_mul (le_abs_self C) h3 (pow_nonneg (by linarith) n) (abs_nonneg _)
  refine h4.trans ?_
  have h5 : 0 ≤ Real.log x ^ n := pow_nonneg hl0 n
  have e : Real.log x ^ n * (|C| * 2 ^ n + 1) =
      |C| * (2 ^ n * Real.log x ^ n) + Real.log x ^ n := by ring
  rw [e]
  linarith

/-- The conditions on `𝔪` alone, for `A_b`. -/
structure Prop12_Size (Ab 𝔪 : ℝ) : Prop where
  /-- the gap mass is large -/
  h64 : 64 ≤ 𝔪
  /-- `Y` against `𝔪` -/
  hY1 : 8 * (2 + Real.log 𝔪) ≤ 𝔪
  /-- `Y²` against `𝔪^{1/2}` -/
  hY2 : (2 + Real.log 𝔪) ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ)
  /-- `Y³` against `𝔪` -/
  hY3 : (2 + Real.log 𝔪) ^ 3 ≤ 𝔪
  /-- the number of stages against `𝔪^{.4}` -/
  hZ : 60 * (2 + Real.log 𝔪) ≤ 𝔪 ^ (0.4 : ℝ)
  /-- the number of corrections against `𝔪^{.13}` -/
  hE : 360 * (2 + Real.log 𝔪) ≤ 𝔪 ^ (0.13 : ℝ)
  /-- the inverse of the incoming state against `𝔟^d` -/
  hG : 12 * (2 + Real.log 𝔪) ≤ 𝔪 ^ (dExp / Ab)
  /-- the constants of `h⁻¹` and `β⁻¹` against `𝔪^d` -/
  hd : 343 ≤ 𝔪 ^ dExp

/-- The conditions hold for all large `𝔪`. -/
private theorem prop12_size {Ab : ℝ} (hAb : 0 < Ab) : ∀ᶠ 𝔪 : ℝ in atTop, Prop12_Size Ab 𝔪 := by
  have hd0 : 0 < dExp := by norm_num [dExp]
  filter_upwards [eventually_ge_atTop (64 : ℝ), prop12_log 8 1 one_pos,
    prop12_log 1 2 (show (0 : ℝ) < 1 / 2 by norm_num), prop12_log 1 3 one_pos,
    prop12_log 60 1 (show (0 : ℝ) < 0.4 by norm_num),
    prop12_log 360 1 (show (0 : ℝ) < 0.13 by norm_num),
    prop12_log 12 1 (div_pos hd0 hAb), (tendsto_rpow_atTop hd0).eventually_ge_atTop 343]
    with 𝔪 h1 h2 h3 h4 h5 h6 h7 h8
  rw [pow_one, Real.rpow_one] at h2
  rw [one_mul] at h3 h4
  rw [Real.rpow_one] at h4
  rw [pow_one] at h5 h6 h7
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `12(2 + log 𝔪) ≤ 𝔟^d` when `𝔪 ≤ 𝔟^{A_b}`. -/
private theorem prop12_size_b {Ab 𝔪 𝔟 : ℝ} (hAb : 0 < Ab) (h : Prop12_Size Ab 𝔪) (h𝔟 : 0 < 𝔟)
    (h𝔪𝔟 : 𝔪 ≤ 𝔟 ^ Ab) : 12 * (2 + Real.log 𝔪) ≤ 𝔟 ^ dExp := by
  have h𝔪0 : 0 < 𝔪 := by linarith [h.h64]
  refine h.hG.trans ?_
  have h2 := Real.rpow_le_rpow h𝔪0.le h𝔪𝔟 (show 0 ≤ dExp / Ab from
    div_nonneg (by norm_num [dExp]) hAb.le)
  rwa [← Real.rpow_mul h𝔟.le, mul_div_cancel₀ _ hAb.ne'] at h2

end Sizes

/-! ### The state conditions -/

/-- `‖(1 − Q)⁻¹‖ ≤ 2` for `‖Q‖ ≤ 1/16`. -/
private theorem prop12_neumann {Q : Matrix (Site l) (Site l) ℂ} (hQ : OpNormLe Q (1 / 16)) :
    IsUnit (1 - Q).det ∧ OpNormLe (1 - Q)⁻¹ 2 := by
  open scoped Matrix.Norms.L2Operator in
  have h1 : ‖Q‖ ≤ 1 / 16 := lateSmoothSteps_norm_le (by norm_num) hQ
  have hu : IsUnit (1 - Q) := isUnit_one_sub_of_norm_lt_one (by linarith)
  have hdet : IsUnit (1 - Q).det := (Matrix.isUnit_iff_isUnit_det _).1 hu
  refine ⟨hdet, (lateSmoothSteps_opNormLe_iff two_pos.le).2 ?_⟩
  have h2 : (1 - Q)⁻¹ = 1 + Q * (1 - Q)⁻¹ := by
    have h := Matrix.mul_nonsing_inv _ hdet
    rw [Matrix.sub_mul, Matrix.one_mul] at h
    exact sub_eq_iff_eq_add.1 h
  have h3 : ‖(1 : Matrix (Site l) (Site l) ℂ)‖ ≤ 1 :=
    lateSmoothSteps_norm_le zero_le_one fun x => by simp
  have h4 := norm_add_le (1 : Matrix (Site l) (Site l) ℂ) (Q * (1 - Q)⁻¹)
  rw [← h2] at h4
  have h5 := norm_mul_le Q (1 - Q)⁻¹
  have h6 := mul_le_mul_of_nonneg_right h1 (norm_nonneg (1 - Q)⁻¹)
  linarith [norm_nonneg (1 - Q)⁻¹]

/-- `SrcState` line by line at one positive solution with `1/2 ≤ y ≤ 2` and the bounds (14.2)
[wa:ordinary]: the inverse from `‖Q‖ ≤ 1/16`, the sum `J₀/K + ‖𝒱‖² + kk/K` from `B/K ≤ 𝔟^{−d/12}`
and the bound of `𝒱`, and the smoothing line. -/
private theorem prop12_srcState {d d₀ : RespData l} {c₀ s 𝔟 Λ A B CP C Δ C₁ b : ℝ} {m : ℂ} {kk : ℕ}
    (hd : SrcRoot d) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2)
    (hO : Ordinary d d₀ c₀ s m 𝔟 Λ A B CP C Δ) (h1 : 2 ≤ C₁) (h2 : CP ≤ C₁)
    (h𝔟 : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 16) (h𝔟0 : 0 < 𝔟)
    (hsum : (1 + C ^ 2 * (1 + Λ) ^ 2) * 𝔟 ^ (-(dExp / 12)) + kk / d.m ≤ b) :
    SrcState d C₁ b kk := by
  obtain ⟨hm, hβ, -⟩ := id hd
  obtain ⟨-, -, -, hQ, -, hJ, hB, hV, -, -, -, hP⟩ := hO
  have hc : ∀ x, 0 ≤ d.mass x := fun x =>
    mul_nonneg (div_nonneg hβ.le hm.le) (sq_nonneg _)
  have hJ0 : 0 ≤ d.J 0 := Real.iSup_nonneg fun a => Finset.sum_nonneg fun b _ =>
    mul_nonneg (mul_nonneg (hc b) (by simp)) (sq_nonneg _)
  have hf : ∀ p f, 0 ≤ fieldNorm p d.mass f := fun p f =>
    Real.rpow_nonneg (Finset.sum_nonneg fun x _ =>
      mul_nonneg (hc x) (Real.rpow_nonneg (abs_nonneg _) _)) _
  obtain ⟨hdet, hinv⟩ := prop12_neumann (lateSteps_opNormLe_mono hQ (Real.rpow_nonneg h𝔟0.le _) h𝔟)
  refine ⟨hd, hy, hdet, lateSteps_opNormLe_mono hinv two_pos.le h1, ?_, fun f => ?_⟩
  · have hε : d.J 0 / d.m ≤ 𝔟 ^ (-(dExp / 12)) := by
      rw [div_le_iff₀ hm, mul_comm]
      exact hJ.trans hB
    have hop : opNorm d.Vc ^ 2 ≤ C ^ 2 * (1 + Λ) ^ 2 * (d.J 0 / d.m) := by
      have h3 : opNorm d.Vc ≤ |C * (1 + Λ) * Real.sqrt (d.J 0 / d.m)| :=
        csInf_le ⟨0, fun _ h => h.1⟩ ⟨abs_nonneg _, fun f => by rw [sq_abs]; exact hV f⟩
      have h4 : 0 ≤ opNorm d.Vc := Real.sInf_nonneg fun _ h => h.1
      calc opNorm d.Vc ^ 2 ≤ |C * (1 + Λ) * Real.sqrt (d.J 0 / d.m)| ^ 2 :=
            pow_le_pow_left₀ h4 h3 2
        _ = _ := by rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (div_nonneg hJ0 hm.le)]
    have h5 : d.J 0 / d.m + C ^ 2 * (1 + Λ) ^ 2 * (d.J 0 / d.m) ≤
        (1 + C ^ 2 * (1 + Λ) ^ 2) * 𝔟 ^ (-(dExp / 12)) := by
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_left hε (by positivity)
    linarith
  · exact (hP f).trans (add_le_add (mul_le_mul_of_nonneg_right h2 (hf 1 f))
      (mul_le_mul_of_nonneg_right h𝔟 (hf 2 f)))

/-- The size of the sum `J₀/K + ‖𝒱‖² + kk/K` for `kk ≤ 𝔪𝔟^{−a_μ}`: at most `𝔟^{−a_b}`,
`a_b = min(d/13, a_μ/2)`. -/
private theorem prop12_sum (Ab C aμ : ℝ) (hAb : 1 ≤ Ab) (haμ : 0 < aμ) :
    ∃ 𝔪₀ : ℝ, 1 ≤ 𝔪₀ ∧ ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab → ∀ Y : ℝ, 0 < Y →
      Y ≤ 2 + Real.log 𝔪 → ∀ kk : ℕ, (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-aμ) →
      (1 + C ^ 2 * (1 + Real.log 𝔪) ^ 2) * 𝔟 ^ (-(dExp / 12)) + kk / (𝔪 / Y) ≤
        𝔟 ^ (-abExp aμ) := by
  have hd0 : 0 < dExp := by norm_num [dExp]
  have ha0 : 0 < abExp aμ := lt_min (by linarith) (by linarith)
  have ha1 : abExp aμ ≤ dExp / 13 := min_le_left _ _
  have ha2 : abExp aμ ≤ aμ / 2 := min_le_right _ _
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 0.08 * dExp := ⟨_, rfl⟩
  have hr1 : abExp aμ < r := by rw [hr]; linarith
  have hr2 : r < dExp / 12 := by rw [hr]; linarith
  obtain ⟨m₁, h11, h1⟩ := PathWarm.path_small Ab 1 (r + 1) (dExp / 12) r hAb zero_le_one
    (ha0.trans hr1) (by linarith) hr2
  obtain ⟨m₂, -, h2⟩ := PathWarm.path_small Ab (2 * (1 + C ^ 2)) (r + 1) r (abExp aμ) hAb
    (by positivity) ha0 (by linarith) hr1
  obtain ⟨m₃, -, h3⟩ := PathWarm.path_small Ab 4 (r + 1) aμ (abExp aμ) hAb (by norm_num) ha0
    (by linarith) (by linarith)
  refine ⟨max m₁ (max m₂ m₃), h11.trans (le_max_left _ _), ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb Y hY hYΛ kk hkk
  simp only [max_le_iff] at h𝔪
  obtain ⟨hm1, hm2, hm3⟩ := h𝔪
  have h𝔪1 : 1 ≤ 𝔪 := h11.trans hm1
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hΛ : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have a1 := (h1 𝔪 𝔟 hm1 h𝔟 h𝔟2 hmb).2
  have a2 := (h2 𝔪 𝔟 hm2 h𝔟 h𝔟2 hmb).2
  have a3 := (h3 𝔪 𝔟 hm3 h𝔟 h𝔟2 hmb).2
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 + Real.log 𝔪 := ⟨_, rfl⟩
  have hx1 : 1 ≤ x := by linarith
  rw [← hx] at a1 a2 a3 ⊢
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 𝔟 ^ (-(dExp / 12)) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := hq ▸ Real.rpow_nonneg h𝔟.le _
  have hμ0 : 0 ≤ 𝔟 ^ (-aμ) := Real.rpow_nonneg h𝔟.le _
  rw [← hq] at a1 ⊢
  have b1 : (1 + C ^ 2 * x ^ 2) * q ≤ (1 + C ^ 2) * x * (1 * x * q) := by
    have : 1 + C ^ 2 * x ^ 2 ≤ (1 + C ^ 2) * x ^ 2 := by nlinarith
    calc _ ≤ (1 + C ^ 2) * x ^ 2 * q := mul_le_mul_of_nonneg_right this hq0
      _ = _ := by ring
  have b2 : (1 + C ^ 2) * x * (1 * x * q) ≤ (1 + C ^ 2) * x * 𝔟 ^ (-r) :=
    mul_le_mul_of_nonneg_left a1 (by positivity)
  have b3 : (kk : ℝ) / (𝔪 / Y) ≤ 2 * x * 𝔟 ^ (-aμ) := by
    rw [div_div_eq_mul_div, div_le_iff₀ h𝔪0]
    calc (kk : ℝ) * Y ≤ 𝔪 * 𝔟 ^ (-aμ) * (2 * x) :=
          mul_le_mul hkk (by linarith) hY.le (by positivity)
      _ = _ := by ring
  linarith

/-! ### The incoming states -/

section Incoming

variable {n : ℕ} {Ωs : Fin (n + 1) → Type} [∀ k, MeasurableSpace (Ωs k)]

private theorem prop12_opSum (A : ℕ → Matrix (Site l) (Site l) ℂ) (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (hA : ∀ i < n, OpNormLe (A i) t) : OpNormLe (∑ i ∈ Finset.range n, A i) (n * t) := by
  open scoped Matrix.Norms.L2Operator in
  have h : ‖∑ i ∈ Finset.range n, A i‖ ≤ ∑ i ∈ Finset.range n, t :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi =>
      lateSmoothSteps_norm_le ht (hA i (Finset.mem_range.1 hi)))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  exact (lateSmoothSteps_opNormLe_iff (mul_nonneg (Nat.cast_nonneg n) ht)).2 h

/-- `C` is symmetric at a positive solution. -/
private theorem prop12_C_symm {d : RespData l} (hd : RootState d) : d.Cᵀ = d.C := by
  obtain ⟨-, -, H, E, hH, hν, hG⟩ := hd
  have hGsym : ∀ x z, d.G z x = d.G x z := fun x z => by
    rw [hG]
    exact root_resolvent_symm hH.1 hH.2 hν.1 x z
  ext a b
  simp only [transpose_apply, RespData.C, of_apply, hGsym a b]
  ring

/-- One installed correction: at an incoming positive solution with `1/2 ≤ y ≤ 2`, `β ≤ 1` and
`‖G⁻¹‖ ≤ 𝔟^d`, the bound of the norm of the correction of an allowed family. -/
private theorem prop12_corr {Ω κ : Type*} (c : StageCorr' l Ω κ) (j : ℕ) (ω : Ω) {d : RespData l}
    {𝔟 : ℝ} (h𝔟 : 1 ≤ 𝔟) (hd : RootState d) (hβ : d.β ≤ 1)
    (hA : c.AllowedAt' (𝔟 ^ (-bcExp)) j ω d) (hy : ∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2)
    (hG : OpNormLe d.G⁻¹ (𝔟 ^ dExp)) :
    OpNormLe ((stageCorrE' c j ω).map Complex.ofReal)
      (1.3 * 2 ^ (1.735 : ℝ) * 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) * d.β ^ (0.265 : ℝ)) := by
  have hL : (realL d).IsSymm := by
    have h1 : (d.C⁻¹)ᵀ = d.C⁻¹ := by rw [transpose_nonsing_inv, prop12_C_symm hd]
    ext x z
    have h2 := congrFun (congrFun h1 x) z
    simp only [transpose_apply] at h2 ⊢
    simp only [realL, of_apply, h2]
  exact stageCorrE'_normLe (Ω := Unit) ⟨fun _ => c.cell j, fun _ _ => c.V j ω, fun _ _ => c.Φ j ω⟩
    (fun _ _ => d) 𝔟 2 0 h𝔟 one_le_two (fun _ _ _ => ⟨hd.1, hβ⟩) (fun _ _ _ => hL)
    (fun _ _ _ => hA) 0 () le_rfl
    (fun x => ⟨by rw [inv_eq_one_div]; exact (hy x).1, (hy x).2⟩) hG

/-- Along a run whose fields at the joins `≤ N` are within `1/2` of `m/Y` and whose potentials are
at most `1`, the incoming states are positive solutions with `‖G⁻¹‖ ≤ 𝔟^d`. -/
private theorem prop12_incoming {κ : Type} {E 𝔪 𝔟 ρ Ab : ℝ} {m : ℂ} (g : GridNodes n)
    (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) {k : ℕ → ℕ} (hk : StrictMono k)
    (ω : GridSpace (Site l) n Ωs) {N : ℕ} (hS : Prop12_Size Ab 𝔪) (h𝔟1 : 1 < 𝔟)
    (h𝔟G : 12 * (2 + Real.log 𝔪) ≤ 𝔟 ^ dExp) (hY0 : 1 / 7 ≤ m.im)
    (hY1 : m.im ≤ 2 + Real.log 𝔪) (hre : |m.re| ≤ 1) (hE : |E| ≤ 5)
    (hN : (N : ℝ) ≤ 60 * Real.log 𝔪)
    (hν : ∀ j ≤ N, ∀ x, ‖(stagePre' E 𝔪 𝔟 ρ m g c k ω j).ν x - m / (m.im : ℂ)‖ ≤ 1 / 2)
    (hX : ∀ j ≤ N, ∀ x, |gridX g (1 / 𝔪) (k j) ω x| ≤ 1)
    (hA : ∀ j ≤ N, c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) :
    ∀ j ≤ N, RootState (stagePre' E 𝔪 𝔟 ρ m g c k ω j) ∧
      IsUnit (stagePre' E 𝔪 𝔟 ρ m g c k ω j).G.det ∧
      OpNormLe (stagePre' E 𝔪 𝔟 ρ m g c k ω j).G⁻¹ (𝔟 ^ dExp) := by
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY : 0 < m.im := by linarith
  have hlog0 : 0 ≤ Real.log 𝔪 := Real.log_nonneg h𝔪1
  have hw : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hmn : ‖m‖ ≤ 1 + m.im := by
    have h := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h
    linarith
  set ℰ := stageCorrE' c with hℰ
  have hs : ∀ j ω, (ℰ j ω).IsSymm := fun j ω => stageCorrE'_isSymm c j ω
  have hy : ∀ j ≤ N, ∀ x, 1 / 2 ≤ (stagePre' E 𝔪 𝔟 ρ m g c k ω j).y x ∧
      (stagePre' E 𝔪 𝔟 ρ m g c k ω j).y x ≤ 2 := fun j hj x => by
    have h1 := (Complex.abs_im_le_norm _).trans (hν j hj x)
    rw [Complex.sub_im, hw, abs_le] at h1
    unfold RespData.y
    constructor <;> linarith [h1.1, h1.2]
  have hroot : ∀ j ≤ N, RootState (stagePre' E 𝔪 𝔟 ρ m g c k ω j) := fun j hj => by
    rcases prop_asm_pre_state E 𝔪 𝔟 ρ m g hs hk h𝔪0 hY h𝔟1 ω j with h | h
    · exact h.2.1
    · exfalso
      have h1 := (hy j hj 0).1
      have h2 : (stagePre' E 𝔪 𝔟 ρ m g c k ω j).y 0 = 0 := by
        change ((stagePreE E 𝔪 𝔟 ρ m g ℰ k ω j).ν 0).im = 0
        rw [h.2]
        rfl
      rw [h2] at h1
      norm_num at h1
  have hβ : ∀ j, (stagePre' E 𝔪 𝔟 ρ m g c k ω j).β =
      m.im ^ 2 * remVar (1 / 𝔪) (gridTime g (k j)) := fun j => rfl
  have hrem : ∀ j, remVar (1 / 𝔪) (gridTime g (k j)) ≤ 1 / 𝔪 := fun j =>
    mul_le_of_le_one_right (one_div_nonneg.2 h𝔪0.le)
      (Real.exp_le_one_iff.2 (neg_nonpos.2 (stb_time_nonneg g _)))
  have hrem0 : ∀ j, 0 ≤ remVar (1 / 𝔪) (gridTime g (k j)) := fun j =>
    mul_nonneg (one_div_nonneg.2 h𝔪0.le) (Real.exp_nonneg _)
  have hY2 : m.im ^ 2 ≤ 𝔪 ^ (1 / 2 : ℝ) := (pow_le_pow_left₀ hY.le hY1 2).trans hS.hY2
  have hβle : ∀ j, (stagePre' E 𝔪 𝔟 ρ m g c k ω j).β ≤ 𝔪 ^ (-(1 / 2) : ℝ) := fun j => by
    rw [hβ]
    refine (mul_le_mul hY2 (hrem j) (hrem0 j) (Real.rpow_nonneg h𝔪0.le _)).trans_eq ?_
    rw [one_div 𝔪, ← Real.rpow_neg_one 𝔪, ← Real.rpow_add h𝔪0]
    norm_num
  have h12 : 12 * max 1 m.im ≤ 𝔟 ^ dExp := by
    refine le_trans (mul_le_mul_of_nonneg_left (max_le (by linarith) hY1) (by norm_num)) h𝔟G
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    refine ⟨hroot j hj, ?_⟩
    set S : Matrix (Site l) (Site l) ℂ :=
      (∑ i ∈ Finset.range j, ℰ i ω).map Complex.ofReal with hSd
    have hℰn : ∀ i < j, OpNormLe ((ℰ i ω).map Complex.ofReal) (6 * 𝔪 ^ (-(0.13 : ℝ))) := by
      intro i hi
      have hβ0 := (hroot i (by omega)).1.le
      have hβ1 : (stagePre' E 𝔪 𝔟 ρ m g c k ω i).β ≤ 1 :=
        (hβle i).trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by norm_num))
      refine lateSteps_opNormLe_mono (prop12_corr c i ω h𝔟1.le (hroot i (by omega)) hβ1
        (hA i (by omega)) (hy i (by omega)) (ih i hi (by omega)).2.2) ?_ ?_
      · exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
          (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg h𝔟0.le _)) (Real.rpow_nonneg hβ0 _)
      · have h5 : (stagePre' E 𝔪 𝔟 ρ m g c k ω i).β ^ (0.265 : ℝ) ≤ 𝔪 ^ (-(0.13 : ℝ)) := by
          refine (Real.rpow_le_rpow hβ0 (hβle i) (by norm_num)).trans ?_
          rw [← Real.rpow_mul h𝔪0.le]
          exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)
        have h6 : 𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp) ≤ 1 := by
          rw [← Real.rpow_add h𝔟0]
          exact Real.rpow_le_one_of_one_le_of_nonpos h𝔟1.le (by norm_num [dExp, bcExp])
        have h7 : (2 : ℝ) ^ (1.735 : ℝ) ≤ 4 := by
          refine (Real.rpow_le_rpow_of_exponent_le one_le_two
            (show (1.735 : ℝ) ≤ ((2 : ℕ) : ℝ) by norm_num)).trans_eq ?_
          rw [Real.rpow_natCast]
          norm_num
        have h8 : 1.3 * (2 : ℝ) ^ (1.735 : ℝ) * (𝔟 ^ (0.735 * dExp) * 𝔟 ^ (-bcExp)) ≤
            6 * 1 := mul_le_mul (by linarith) h6 (mul_nonneg (Real.rpow_nonneg h𝔟0.le _)
            (Real.rpow_nonneg h𝔟0.le _)) (by norm_num)
        have h9 := mul_le_mul h8 h5 (Real.rpow_nonneg hβ0 _) (by norm_num)
        linear_combination h9
    have hS1 : OpNormLe S 1 := by
      have h6 : 0 ≤ 6 * 𝔪 ^ (-(0.13 : ℝ)) :=
        mul_nonneg (by norm_num) (Real.rpow_nonneg h𝔪0.le _)
      have e : S = ∑ i ∈ Finset.range j, (ℰ i ω).map Complex.ofReal := by
        rw [hSd]
        ext a b
        simp only [Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]
      have hjN : (j : ℝ) ≤ 60 * Real.log 𝔪 := le_trans (by exact_mod_cast hj) hN
      rw [e]
      refine lateSteps_opNormLe_mono (prop12_opSum _ j h6 hℰn) (mul_nonneg (Nat.cast_nonneg j) h6)
        ((mul_le_mul_of_nonneg_right hjN h6).trans ?_)
      rw [Real.rpow_neg h𝔪0.le, ← mul_assoc, ← div_eq_mul_inv,
        div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
      linarith [hS.hE]
    set μ := (stagePreRootE E 𝔪 𝔟 ρ m g ℰ k ω j).getD 0 with hμ
    have hPre : stagePre' E 𝔪 𝔟 ρ m g c k ω j =
        baseData (hopping l + ((m.im⁻¹ : ℝ) : ℂ) • S) E (1 / 𝔪) m.im
          (gridX g (1 / 𝔪) (k j) ω, gridTime g (k j)) μ := rfl
    have hμn : ∀ x, ‖μ x‖ ≤ 𝔪 := fun x => by
      have h1 : (stagePre' E 𝔪 𝔟 ρ m g c k ω j).ν x = μ x / (m.im : ℂ) := rfl
      have h2 := (norm_le_norm_add_norm_sub' ((stagePre' E 𝔪 𝔟 ρ m g c k ω j).ν x)
        (m / (m.im : ℂ))).trans (add_le_add le_rfl (hν j hj x))
      rw [h1, norm_div, norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY,
        add_mul, div_mul_cancel₀ _ hY.ne'] at h2
      linarith [hS.hY1]
    have hR := hroot j hj
    rw [hPre] at hR ⊢
    have h := BorelJoinStep_incoming S E (1 / 𝔪) m.im hY _ μ (one_div_pos.2 h𝔪0) hR hS1
      (fun x => hX j hj x) hE fun x => by
        refine (mul_le_mul (hrem j) (hμn x) (norm_nonneg _) (one_div_nonneg.2 h𝔪0.le)).trans_eq ?_
        exact one_div_mul_cancel h𝔪0.ne'
    exact ⟨h.1, lateSteps_opNormLe_mono h.2 (by positivity) h12⟩
omit [NeZero l] in
/-- At most `60 log 𝔪` stages of length at least `1` fit before the time `60 log 𝔪`. -/
private theorem prop12_stages (g : GridNodes n) {L₀ s₀ Λ : ℝ} {N : ℕ} {k : ℕ → ℕ} (hL : 1 ≤ L₀)
    (h : IsStageDiv g L₀ s₀ (60 * Λ) N k) : (N : ℝ) ≤ 60 * Λ := by
  have h1 : ∑ i ∈ Finset.range N, (1 : ℝ) ≤
      ∑ i ∈ Finset.range N, (gridTime g (k (i + 1)) - gridTime g (k i)) :=
    Finset.sum_le_sum fun i hi => hL.trans (h.2.2.2.2 i (Finset.mem_range.1 hi)).1
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    Finset.sum_range_sub (fun i => gridTime g (k i)), h.2.2.2.1] at h1
  linarith [stb_time_nonneg g (k 0)]

omit [NeZero l] in
/-- The potential at the joins is at most `1`, from the start bound and the increments of the
stages. -/
private theorem prop12_potential {Ab 𝔪 : ℝ} (hS : Prop12_Size Ab 𝔪) (g : GridNodes n)
    {k : ℕ → ℕ} {N : ℕ} (hN : (N : ℝ) ≤ 60 * Real.log 𝔪) (ω : GridSpace (Site l) n Ωs)
    (h0 : ω ∈ startPot 𝔪 g (k 0)) (hT : ∀ j < N, ω ∈ potTest 𝔪 g k j) :
    ∀ j ≤ N, ∀ x, |gridX g (1 / 𝔪) (k j) ω x| ≤ 1 := by
  intro j hj x
  have h𝔪0 : 0 < 𝔪 := by linarith [hS.h64]
  have h1 : ∀ i ≤ N, |gridX g (1 / 𝔪) (k i) ω x| ≤ (1 + i) * 𝔪 ^ (-(0.4 : ℝ)) := by
    intro i
    induction i with
    | zero =>
      intro _
      simpa using h0 x
    | succ i ih =>
      intro hi
      have h2 := hT i (by omega) x
      have h3 := abs_sub_abs_le_abs_sub (gridX g (1 / 𝔪) (k (i + 1)) ω x)
        (gridX g (1 / 𝔪) (k i) ω x)
      have h4 := ih (by omega)
      push_cast
      linear_combination h2 + h3 + h4
  have hjN : (j : ℝ) ≤ N := by exact_mod_cast hj
  refine (h1 j hj).trans ?_
  rw [Real.rpow_neg h𝔪0.le, ← div_eq_mul_inv, div_le_one (Real.rpow_pos_of_pos h𝔪0 _)]
  linarith [hS.hZ]

end Incoming

/-! ### The join conditions -/

section JumpPart

private theorem prop12_wNorm_nonneg (p : ℝ) {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    (x : Site l → ℂ) : 0 ≤ wNorm p c x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun a _ =>
    mul_nonneg (Real.rpow_nonneg (hc a) _) (Real.rpow_nonneg (norm_nonneg _) _)) _

private theorem prop12_mix_mono {c : Site l → ℝ} (hc : ∀ a, 0 ≤ c a)
    {M : Matrix (Site l) (Site l) ℂ} {t t' : ℝ} (h : MixLe c M t) (ht : t ≤ t') : MixLe c M t' :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right ht (prop12_wNorm_nonneg _ hc x))

/-- The scales at time `s ≤ 60 log 𝔪`: `h = Y³e^{−s}/𝔪²`, with `𝔪^{−62}/343 ≤ h ≤ 1` and
`β ≥ 𝔪^{−61}/49`. -/
private theorem prop12_scales {Ab 𝔪 Y s : ℝ} (hS : Prop12_Size Ab 𝔪) (hY0 : 1 / 7 ≤ Y)
    (hY1 : Y ≤ 2 + Real.log 𝔪) (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) :
    0 < Y ^ 2 * remVar (1 / 𝔪) s ∧ 0 < 𝔪 / Y ∧
      Y ^ 2 * remVar (1 / 𝔪) s / (𝔪 / Y) ≤ 1 ∧
      (𝔪 ^ 62 * 343)⁻¹ ≤ Y ^ 2 * remVar (1 / 𝔪) s / (𝔪 / Y) ∧
      (𝔪 ^ 61 * 49)⁻¹ ≤ Y ^ 2 * remVar (1 / 𝔪) s := by
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < Y := by linarith
  have hexp : Real.exp (60 * Real.log 𝔪) = 𝔪 ^ 60 := by
    rw [show (60 : ℝ) * Real.log 𝔪 = ((60 : ℕ) : ℝ) * Real.log 𝔪 by norm_num,
      Real.exp_natCast_mul, Real.exp_log h𝔪0]
  have he : (𝔪 ^ 60)⁻¹ ≤ Real.exp (-s) := by
    rw [← hexp, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by linarith)
  have he0 := Real.exp_pos (-s)
  have he1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hβ : Y ^ 2 * remVar (1 / 𝔪) s = Y ^ 2 * Real.exp (-s) / 𝔪 := by
    rw [remVar]
    ring
  have hh : Y ^ 2 * remVar (1 / 𝔪) s / (𝔪 / Y) = Y ^ 3 * Real.exp (-s) / 𝔪 ^ 2 := by
    rw [hβ]
    field_simp
  refine ⟨by rw [hβ]; positivity, by positivity, ?_, ?_, ?_⟩
  · rw [hh, div_le_one (by positivity)]
    have h1 : Y ^ 3 ≤ 𝔪 := (pow_le_pow_left₀ hY.le hY1 3).trans hS.hY3
    have h2 : Y ^ 3 * Real.exp (-s) ≤ 𝔪 * 1 := mul_le_mul h1 he1 he0.le h𝔪0.le
    nlinarith
  · rw [hh, le_div_iff₀ (by positivity)]
    have h1 : (1 / 7 : ℝ) ^ 3 ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY0 3
    have h2 : (1 / 7 : ℝ) ^ 3 * (𝔪 ^ 60)⁻¹ ≤ Y ^ 3 * Real.exp (-s) :=
      mul_le_mul h1 he (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    field_simp
    norm_num
  · rw [hβ, le_div_iff₀ h𝔪0]
    have h1 : (1 / 7 : ℝ) ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ (by norm_num) hY0 2
    have h2 : (1 / 7 : ℝ) ^ 2 * (𝔪 ^ 60)⁻¹ ≤ Y ^ 2 * Real.exp (-s) :=
      mul_le_mul h1 he (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    field_simp
    norm_num

/-- The hypotheses of Proposition 9 [co:jump] at an incoming positive solution with the lines
(14.2) [wa:ordinary], (14.3) [wa:spatial], `Δ ≤ 1/2`, and `‖G⁻¹‖ ≤ 𝔟^d`, for large caps. -/
private theorem prop12_jump {d d₀ : RespData l} {Ab c₀ s 𝔪 𝔟 Λ As Bs CP C Δ aS bS R : ℝ} {m : ℂ}
    {Fam : Set (Site l → ℝ)} (hS : Prop12_Size Ab 𝔪) (h𝔟1 : 1 < 𝔟)
    (h𝔟q : 𝔟 ^ (-(dExp / 10000)) ≤ 1 / 16) (hY0 : 1 / 7 ≤ m.im) (hY1 : m.im ≤ 2 + Real.log 𝔪)
    (hre : |m.re| ≤ 1) (hdm : d.m = 𝔪 / m.im) (hdβ : d.β = m.im ^ 2 * remVar (1 / 𝔪) s)
    (hs0 : 0 ≤ s) (hs : s ≤ 60 * Real.log 𝔪) (hl : 𝔪 ^ 32 ≤ (l : ℝ))
    (hord : Ordinary d d₀ c₀ s m 𝔟 Λ As Bs CP C Δ) (hΔ : Δ ≤ 1 / 2) (hCP : 0 ≤ CP) (hC : 0 ≤ C)
    (hpsd : LoewnerLe 0 (refL d₀.Lap c₀ s)) (hSp : SpatialFirst d Fam aS bS R C)
    (hFam : distFam ⊆ Fam) (hroot : RootState d) (hGu : IsUnit d.G.det)
    (hG : OpNormLe d.G⁻¹ (𝔟 ^ dExp)) :
    JumpHyp d d₀ c₀ s 𝔪 𝔟 (|As| + |Bs| + 1) (|As| + |Bs| + 1) (C + CP + 20) aS bS R := by
  obtain ⟨hν, hlow, -, hQ, -, hJ, -, -, hmix, hdiag, hmixN, -⟩ := hord
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have h𝔟0 : 0 < 𝔟 := by linarith
  have hY : 0 < m.im := by linarith
  have hlog1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9, hS.h64]
  have hw : (m / (m.im : ℂ)).im = 1 := by rw [Complex.div_ofReal_im, div_self hY.ne']
  have hwn : ‖m / (m.im : ℂ)‖ ≤ 8 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hY.le, div_le_iff₀ hY]
    have h := Complex.norm_le_abs_re_add_abs_im m
    rw [abs_of_pos hY] at h
    linarith
  have hmass : ∀ a, 0 ≤ d.mass a := fun a => ((field_markov d hroot).2.2.2.2.1 a).le
  set A' := |As| + |Bs| + 1 with hA'
  have hA1 : 1 ≤ A' := by linarith [abs_nonneg As, abs_nonneg Bs]
  have hAs : As ^ 2 ≤ A' ^ 2 := by
    rw [← sq_abs As]
    exact pow_le_pow_left₀ (abs_nonneg _) (by linarith [abs_nonneg Bs]) 2
  have hBs : Bs ≤ A' := (le_abs_self Bs).trans (by linarith [abs_nonneg As])
  set C' := C + CP + 20 with hC'
  have hC1 : 1 ≤ C' := by linarith
  have hC0 : 0 ≤ C' := by linarith
  have hCinv : C'⁻¹ ≤ 1 / 7 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  obtain ⟨s1, s2, s3, s4, s5⟩ := prop12_scales hS hY0 hY1 hs0 hs
  have hdh : d.h = m.im ^ 2 * remVar (1 / 𝔪) s / (𝔪 / m.im) := by rw [RespData.h, hdβ, hdm]
  have hmY : 𝔪 / d.m = m.im := by rw [hdm, div_div_cancel₀ h𝔪0.ne']
  have hd1 : 1 ≤ 𝔪 ^ dExp := by linarith [hS.hd]
  refine ⟨fun x => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hGu, hG, ?_, ?_, ?_, ?_, hl⟩
  · have h1 := (hν x).trans hΔ
    have h2 := (Complex.abs_im_le_norm _).trans h1
    rw [Complex.sub_im, hw, abs_le] at h2
    have h3 := norm_le_norm_add_norm_sub' (d.ν x) (m / (m.im : ℂ))
    unfold RespData.y
    exact ⟨by linarith, by linarith [h2.1], by linarith [h2.2]⟩
  · refine lateSteps_opNormLe_mono hQ (Real.rpow_nonneg h𝔟0.le _)
      (h𝔟q.trans (by norm_num))
  · intro f
    refine le_trans ?_ (hlow f)
    have h6 := hpsd f
    rw [zero_mulVec, dotProduct_zero] at h6
    rw [smul_mulVec, dotProduct_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) h6
  · exact (hJ.trans hBs).trans (le_mul_of_one_le_left (by linarith) hC1)
  · refine (le_self_pow₀ hA1 (by norm_num : (4 : ℕ) ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hC1)
  · exact prop12_mix_mono hmass hmix (hAs.trans (le_mul_of_one_le_left (sq_nonneg _) hC1))
  · exact fun w hw x => (hdiag w hw x).trans (by linarith)
  · intro w hw
    have hkw : 𝔟 ^ aExp ≤ 𝔟 ^ kwExp :=
      Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [aExp, kwExp])
    refine prop12_mix_mono hmass (hmixN w hw) (mul_le_mul ?_ hAs (sq_nonneg _) ?_)
    · exact mul_le_mul (by linarith) hkw (Real.rpow_nonneg h𝔟0.le _) hC0
    · exact mul_nonneg hC0 (Real.rpow_nonneg h𝔟0.le _)
  · refine ⟨fun x => (hSp.1 x).trans (by linarith), fun w hw F hF σ hσ => ?_⟩
    exact lateSteps_opNormLe_mono (hSp.2 w hw F (hFam hF) σ hσ) hC (by linarith)
  · rw [hmY]
    exact hCinv.trans hY0
  · rw [hmY]
    have h1 : 20 * Real.log 𝔪 ≤ C' * Real.log 𝔪 :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h3 : (𝔪 ^ (31 + dExp))⁻¹ ≤ Real.sqrt d.h := by
      refine Real.le_sqrt_of_sq_le (le_trans ?_ (s4.trans_eq hdh.symm))
      have h4 : (𝔪 ^ (31 + dExp)) ^ 2 = 𝔪 ^ 62 * (𝔪 ^ dExp) ^ 2 := by
        rw [Real.rpow_add h𝔪0, mul_pow]
        congr 1
        rw [show (31 : ℝ) = ((31 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
      rw [inv_pow, h4]
      refine inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact hS.hd.trans (le_self_pow₀ hd1 two_ne_zero)
    have h9 := inv_anti₀ (inv_pos.2 (Real.rpow_pos_of_pos h𝔪0 _)) h3
    rwa [inv_inv, inv_eq_one_div] at h9
  · have h3 := inv_anti₀ (inv_pos.2 (by positivity)) (s5.trans_eq hdβ.symm)
    rw [inv_inv] at h3
    rw [one_div]
    refine h3.trans ?_
    rw [Real.rpow_add h𝔪0, show (61 : ℝ) = ((61 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (by linarith [hS.hd]) (by positivity)

/-- A positive solution in the form of Proposition 9 [co:jump]. -/
private theorem prop12_root {d : RespData l} (hd : RootState d) : SrcRoot d := by
  obtain ⟨hL, hC⟩ := conjPassiveCol_lap d hd
  obtain ⟨hβ, hm, H, E, hH, hν, hG⟩ := hd
  refine ⟨hm, hβ, fun x => hν.2.2 x, fun x => ?_, hL, ?_⟩
  · rw [hG]; exact hν.2.1 x
  · rw [hC, Complex.ofReal_one, mul_one]

/-- `|y − 1| ≤ Δ` from the first line of (14.2) [wa:ordinary], since `Im (m/Y) = 1`. -/
private theorem prop12_field {d d₀ : RespData l} {c₀ s 𝔟 Λ A B CP C Δ : ℝ} {m : ℂ} (hY : 0 < m.im)
    (hO : Ordinary d d₀ c₀ s m 𝔟 Λ A B CP C Δ) (hΔ : Δ ≤ 1 / 2) (x : Site l) :
    1 / 2 ≤ d.y x ∧ d.y x ≤ 2 := by
  have h1 := (Complex.abs_im_le_norm (d.ν x - m / (m.im : ℂ))).trans ((hO.1 x).trans hΔ)
  have h2 : (m / (m.im : ℂ)).im = 1 := by
    rw [Complex.div_ofReal_im, div_self hY.ne']
  rw [Complex.sub_im, h2] at h1
  have h3 := abs_le.1 h1
  change 1 / 2 ≤ (d.ν x).im ∧ (d.ν x).im ≤ 2
  constructor <;> linarith

/-- `SrcJoinOK` at one join: Proposition 9 [co:jump] at a positive solution with `1/2 ≤ y ≤ 2` and
the passive line of (14.2) [wa:ordinary] gives the root at the corrected state and the sandwich form
(15.11) [co:sand]. -/
private theorem prop12_join (Ab CL CP C aS bS Cc Cg : ℝ) (hAb : 1 ≤ Ab) (hC : 0 < C) (haS : 0 < aS)
    (hbS : 0 < bS) (hb1 : bS < 1) (hCc : 0 < Cc) (hCg : 0 < Cg) :
    ∃ 𝔪₀ : ℝ, ∀ 𝔪 𝔟 : ℝ, 𝔪₀ ≤ 𝔪 → 0 < 𝔟 → 𝔟 ≤ 2 * 𝔪 → 𝔪 ≤ 𝔟 ^ Ab →
    ∀ (l : ℕ) [NeZero l], Even l → (l : ℝ) ≤ 𝔪 ^ (CL + 1) →
    ∀ R : ℝ, 1 ≤ R → R ≤ 𝔟 ^ dExp →
    ∀ (d d₀ : RespData l) (c₀ s A B C₁ : ℝ), SrcRoot d → (∀ x, 1 / 2 ≤ d.y x ∧ d.y x ≤ 2) →
    (∀ w : ℝ, 1 ≤ w → ∀ x, (passiveN d.C w x x).re / (d.m * d.mass x) ≤ CP) →
    (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP ≤ C₁ →
    Stage.JumpHyp d d₀ c₀ s 𝔪 𝔟 A B C aS bS R → 0 < A → LocalPoinc d Cg →
    ∀ (κ : Type) (cell : Site l → κ) (V Φ : κ → Matrix (Site l) (Site l) ℝ), CellGeom d cell Cc →
    (∀ i, SymOpLe (Φ i) (𝔟 ^ (-bcExp)) ∧ cellBlock cell i (Φ i) = Φ i ∧
      OwnCopyLe (cellBlock cell i (V i)) (cellZ d cell i) (fun x => Real.sqrt (d.β * d.y x))) →
    JumpOk d (cellEtot cell V Φ) (tStar 𝔟) ∧
      SrcJoinOK d (jumpState d (cellEtot cell V Φ) (tStar 𝔟)) 𝔟 C₁ := by
  obtain ⟨m₁, hj⟩ := jump_rest' C aS bS (CL + 1) Ab Cc Cg hC haS hbS hb1 hAb hCc hCg
  obtain ⟨m₂, -, hs₂⟩ := PathWarm.path_pow Ab (3 * bsExp / 4) (1 / 2) hAb (by norm_num [bsExp])
    (by norm_num)
  refine ⟨max m₁ m₂, ?_⟩
  intro 𝔪 𝔟 h𝔪 h𝔟 h𝔟2 hmb l _ hl hlB R hR1 hR2 d d₀ c₀ s A B C₁ hd hy hp hC₁ hJ hA hP κ cell V Φ hG
    hAl
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔟1, hζ⟩ := hs₂ 𝔪 𝔟 h𝔪.2 h𝔟 hmb
  obtain ⟨hm, hβ, hy0, hdiag, hL, hroot⟩ := id hd
  obtain ⟨hok, ⟨u, F, t₁, t₂, t₃, ht, ht3, hu, hr, hF, hν', hC', hRF⟩, hdiag', hβ', hroot', hL',
    -⟩ := hj 𝔪 𝔟 h𝔪.1 h𝔟 h𝔟2 hmb l hl hlB R hR1 hR2 d d₀ c₀ s A B hJ hA hβ hroot hL hdiag hP κ
      cell V Φ hG hAl
  refine ⟨hok, ?_⟩
  set d' := jumpState d (cellEtot cell V Φ) (tStar 𝔟) with hd'
  have hm' : d'.m = d.m := by rw [hd', jumpState]; split_ifs; rfl
  have hβe : d'.β = d.β := by rw [hd', jumpState]; split_ifs; rfl
  have ht1 : 0 ≤ t₁ := (norm_nonneg _).trans (hu 0)
  have ht2 : 0 ≤ t₂ := (abs_nonneg _).trans (hr 0)
  have hb1' : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-(3 * bsExp / 4)) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, bsExp])
  have hb2 : 𝔟 ^ (-bjExp) ≤ 𝔟 ^ (-bsExp) :=
    Real.rpow_le_rpow_of_exponent_le h𝔟1.le (by norm_num [bjExp, bsExp])
  have hy' : ∀ x, 0 < d'.y x := fun x => by
    have e : d'.y x = d.y x * (1 + (u x).im) := by
      change (d'.ν x).im = _
      rw [hν']
      simp [RespData.y]
      ring
    have h1 := (Complex.abs_im_le_norm (u x)).trans (hu x)
    rw [e]
    exact mul_pos (hy0 x) (by linarith [(abs_le.1 h1).1])
  -- (15.7) [co:diag] at `p = 1.02` from the passive line at the widths `2^k`
  have hdg : ∀ x, dpow 1.02 (realL d) x x ≤
      (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP * jumpW d x := by
    refine fun x => diag_le (by norm_num) (by norm_num) hL (fun k z => ?_) x
    have h2 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hw : d.m * d.mass z = jumpW d z := by
      simp only [RespData.mass, RespData.h, jumpW]
      field_simp
    have hw0 : 0 < jumpW d z := mul_pos hβ (pow_pos (hy0 z) 2)
    have h := hp (2 ^ k) h2 z
    rwa [hw, div_le_iff₀ hw0, PathWarm.path_passive d hroot hL (by positivity) z] at h
  exact ⟨hd, ⟨hm' ▸ hm, hβ', hy', hdiag', hL', hroot'⟩, hy,
    fun x => (hdg x).trans (mul_le_mul_of_nonneg_right hC₁ (mul_pos hβ (pow_pos (hy0 x) 2)).le),
    jumpSand_of_rest hm' hβe hζ ⟨u, F, _, t₂, t₃, ht3, by linarith, by linarith, hr, hF, hν', hC',
      hRF⟩⟩

end JumpPart

/-! ### The inputs of the propagation -/

/-- The inputs of the source propagation in the central window: the frame of §24.5 [rg:sources],
the source-state conditions from (14.2) [wa:ordinary], and the join conditions from Proposition 9
[co:jump] on histories with bounded potential increments. -/
theorem central_inputs (aE cg Cg Ab Bs CP B₀ aρ CF Cc aEnd bS L₀ C ϑ aμ : ℝ) (haE : 0 < aE)
    (hcg : 0 < cg) (hCg : 0 < Cg) (hAb : 1 ≤ Ab) (hBs : 0 < Bs) (hCP : 0 < CP) (hB₀ : 31 ≤ B₀)
    (haρ : 19 ≤ aρ) (hCc : 0 < Cc) (haEnd : 0 < aEnd) (hbS : 0 < bS) (hbS1 : bS < 1) (hL₀ : 1 ≤ L₀)
    (hC : 0 < C) (hϑ : 0 < ϑ) (haμ : 0 < aμ) :
    ∃ C₁ CY 𝔪₀ : ℝ, 1 ≤ C₁ ∧ 1 ≤ CY ∧ ∀ 𝔪 𝔟 Ag : ℝ, 𝔪₀ ≤ 𝔪 →
    ∀ (l : ℕ) [NeZero l] (E : ℝ) (m : ℂ) (n : ℕ) (Ωs : Fin (n + 1) → Type)
      [∀ k, MeasurableSpace (Ωs k)] (g : GridNodes n) (N : ℕ) (k : ℕ → ℕ),
    StageFrame aE cg Cg Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k →
    RunFrame CY Ab B₀ L₀ Ag 𝔪 𝔟 l E m g N k ∧
    ∀ Fam : Finset (Site l → ℝ), FamOK Fam CF →
    let ρ := ((l : ℝ) ^ 2) ^ (-aρ)
    ∀ (κ : Type) (c : StageCorr' l (GridSpace (Site l) n Ωs) κ) (ω : GridSpace (Site l) n Ωs),
    (∀ j ≤ N, c.AllowedAt' (𝔟 ^ (-bcExp)) j ω (stagePre' E 𝔪 𝔟 ρ m g c k ω j)) →
    (∀ j ≤ N, CellGeom (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (c.cell j) Cc) →
    ω ∈ startPot 𝔪 g (k 0) →
    (∀ kk : ℕ, (kk : ℝ) ≤ 𝔪 * 𝔟 ^ (-aμ) →
      (∀ i, k 0 ≤ i → i ≤ k N →
        OrdAt Bs CP C ϑ 𝔪 𝔟 l E m (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i) →
        SrcState (stageData' E 𝔪 𝔟 ρ m g c k ω i) C₁ (𝔟 ^ (-abExp aμ)) kk) ∧
      ∀ j ≤ N, OrdAt Bs CP C ϑ 𝔪 𝔟 l E m (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (gridTime g (k j)) →
        SrcState (stagePre' E 𝔪 𝔟 ρ m g c k ω j) C₁ (𝔟 ^ (-abExp aμ)) kk) ∧
    ∀ j ≤ N, (∀ j' < j, ω ∈ potTest 𝔪 g k j') →
      (∀ j' ≤ j,
        OrdAt Bs CP C ϑ 𝔪 𝔟 l E m (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j')) ∧
        SpatialFirst (stagePre' E 𝔪 𝔟 ρ m g c k ω j') ↑Fam aEnd bS
          (capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j'))) C) →
      SrcJoinOK (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) 𝔟 C₁ := by
  obtain ⟨Cd, hCd⟩ : ∃ Cd : ℝ,
      Cd = (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) := ⟨_, rfl⟩
  obtain ⟨C₁, hC₁⟩ : ∃ C₁, C₁ = max 2 (max CP (Cd * CP)) := ⟨_, rfl⟩
  have c1 : 2 ≤ C₁ := hC₁ ▸ le_max_left _ _
  have c2 : CP ≤ C₁ := hC₁ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have c3 : (2 : ℝ) ^ ((1.02 : ℝ) + 1) / (1 - 2 ^ (1 - (1.02 : ℝ))) * CP ≤ C₁ := by
    rw [← hCd, hC₁]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hAb0 : 0 < Ab := by linarith
  have hcf : 0 < cg / 7 := by positivity
  have hC' : 0 < C + CP + 20 := by linarith
  obtain ⟨m₁, h₁⟩ := centralFrame_root aE cg Cg haE Ab
  obtain ⟨m₂, h₂⟩ := centralFrame_delta aE cg Cg haE ⟨1, 0, C, ϑ⟩ hϑ hC (1 / 2) (by norm_num) Ab
  obtain ⟨m₃, h₃⟩ := Filter.eventually_atTop.1 (prop12_size hAb0)
  obtain ⟨m₄, -, h₄⟩ := PathWarm.path_pow Ab (dExp / 10000) (1 / 16) hAb (by norm_num [dExp])
    (by norm_num)
  obtain ⟨m₅, -, h₅⟩ := prop12_sum Ab C aμ hAb haμ
  obtain ⟨m₆, h₆⟩ := prop12_join Ab B₀ CP (C + CP + 20) aEnd bS Cc (6400 / (cg / 7) + 800) hAb hC'
    haEnd hbS hbS1 hCc (by positivity)
  obtain ⟨m₇, h₇⟩ := BorelJoinPoinc_localPoinc (centralFrame aE cg Cg) hcf
    (centralFrame_base _ _ _) (centralFrame_root _ _ _ haE)
    (centralFrame_symbol _ _ _ haE hcg hCg) Ab hAb
  refine ⟨C₁, 7, max m₁ (max m₂ (max m₃ (max m₄ (max m₅ (max m₆ m₇))))), by linarith,
    by norm_num, ?_⟩
  intro 𝔪 𝔟 Ag h𝔪 l _ E m n Ωs _ g N k hf
  simp only [max_le_iff] at h𝔪
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := h𝔪
  obtain ⟨hY0, hY1, hre⟩ := h₁ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k n1 hf
  have hΔ := (h₂ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k n2 hf).2
  change C * m.im ^ (-(0.15 : ℝ)) + 𝔟 ^ (-ϑ) ≤ 1 / 2 at hΔ
  have hS := h₃ 𝔪 n3
  rw [one_mul] at hY1
  obtain ⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, hEa, hfree, hgapR, hmesh, hdiv⟩ := id hf
  obtain ⟨h𝔟1, h𝔟q⟩ := h₄ 𝔪 𝔟 n4 h𝔟 hmb
  have h𝔪1 : (1 : ℝ) ≤ 𝔪 := by linarith [hS.h64]
  have h𝔪0 : 0 < 𝔪 := by linarith
  have hY : 0 < m.im := by linarith
  have hΛ1 : 1 ≤ Real.log 𝔪 := by
    rw [Real.le_log_iff_exp_le h𝔪0]
    linarith [Real.exp_one_lt_d9, hS.h64]
  have hE1 : |E| ≤ 1 :=
    hEa.trans (Real.rpow_le_one_of_one_le_of_nonpos h𝔪1 (by linarith))
  refine ⟨⟨h𝔟, h𝔟2, hmb, hl, hl32, hlB, by linarith, hY0, by linarith, hfree, hmesh, hdiv⟩, ?_⟩
  intro Fam hFam ρ κ c ω hA hG hstart
  have hs : ∀ j ω, (stageCorrE' c j ω).IsSymm := stageCorrE'_isSymm c
  obtain ⟨hkm, -, hk0, hkN, -⟩ := id hdiv
  have hdm : 1 / (1 / 𝔪 * m.im) = 𝔪 / m.im := by field_simp
  -- the root of an incoming state
  have hPr : ∀ j, OrdAt Bs CP C ϑ 𝔪 𝔟 l E m (stagePre' E 𝔪 𝔟 ρ m g c k ω j) (gridTime g (k j)) →
      (stagePreRootE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω j).isSome ∧
        RootState (stagePre' E 𝔪 𝔟 ρ m g c k ω j) := fun j hO =>
    PathWarm.path_preRoot E 𝔪 𝔟 ρ m g _ k hs hkm h𝔪0 hY h𝔟1 ω j
      fun x => one_half_pos.trans_le (prop12_field hY hO hΔ x).1
  constructor
  · -- the state conditions
    intro kk hkk
    have hsum := h₅ 𝔪 𝔟 n5 h𝔟 h𝔟2 hmb m.im hY hY1 kk hkk
    constructor
    · intro i hi _ hO
      have hy := fun x => prop12_field hY hO hΔ x
      have hr := PathWarm.path_dataRoot E 𝔪 𝔟 ρ m g _ k hs hkm h𝔪0 hY h𝔟1 ω i hi
        fun x => one_half_pos.trans_le (hy x).1
      have hmm : (stageData' E 𝔪 𝔟 ρ m g c k ω i).m = 𝔪 / m.im := by
        change (stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω i).m = _
        simp [stageDataE, not_lt.2 hi, baseData, div_eq_mul_inv, mul_comm]
      exact prop12_srcState (prop12_root hr) hy hO c1 c2 h𝔟q h𝔟 (by rw [hmm]; exact hsum)
    · intro j _ hO
      have hmm : (stagePre' E 𝔪 𝔟 ρ m g c k ω j).m = 𝔪 / m.im := hdm
      exact prop12_srcState (prop12_root (hPr j hO).2) (fun x => prop12_field hY hO hΔ x) hO c1 c2
        h𝔟q h𝔟 (by rw [hmm]; exact hsum)
  · -- the join conditions
    intro j hj hT hpre
    have hjN : (j : ℝ) ≤ 60 * Real.log 𝔪 :=
      le_trans (by exact_mod_cast hj) (prop12_stages g hL₀ hdiv)
    have hX := prop12_potential hS g hjN ω hstart hT
    obtain ⟨hO, hSp⟩ := hpre j le_rfl
    obtain ⟨hroot, hGu, hGi⟩ := prop12_incoming (E := E) (ρ := ρ) g c hkm ω hS h𝔟1
      (prop12_size_b hAb0 hS h𝔟 hmb) hY0 hY1 hre (by linarith) hjN
      (fun j' hj' x => ((hpre j' hj').1.1 x).trans hΔ) hX (fun j' hj' => hA j' (hj'.trans hj))
      j le_rfl
    have hgap : FreeGapHyp l 𝔪 E m cg Cg := hgapR 𝔪 (by
      nth_rewrite 2 [← Real.rpow_one 𝔪]
      exact Real.rpow_le_rpow_of_exponent_le h𝔪1 (by norm_num)) le_rfl m hfree
    have hs0 : 0 ≤ gridTime g (k j) := stb_time_nonneg g _
    have hs1 : gridTime g (k j) ≤ 60 * Real.log 𝔪 := hkN ▸ stb_time_mono g (hkm.monotone hj)
    have hJ := prop12_jump hS h𝔟1 h𝔟q hY0 hY1 hre hdm rfl hs0 hs1 hl32 hO hΔ hCP.le hC.le
      (lateSteps_refL_nonneg h𝔪0 hcg hfree hgap hs0) hSp hFam.2.1 hroot hGu hGi
    have hsj0 : dExp * Real.log 𝔟 ≤ gridTime g (k j) :=
      hk0 ▸ stb_time_mono g (hkm.monotone (Nat.zero_le _))
    have hd1 : 1 ≤ 𝔟 ^ dExp := Real.one_le_rpow h𝔟1.le (by norm_num [dExp])
    have hR2 : capLen 𝔟 (dExp * Real.log 𝔟) (gridTime g (k j)) ≤ 𝔟 ^ dExp :=
      max_le hd1 (mul_le_of_le_one_right (by linarith) (Real.exp_le_one_iff.2 (by linarith)))
    have hh : (stagePre' E 𝔪 𝔟 ρ m g c k ω j).h =
        (clData (l := l) E (1 / 𝔪) m.im (0, 0) (fun _ => m)).h * Real.exp (-gridTime g (k j)) :=
      BorelJoinPoinc_baseData_h _ E E (1 / 𝔪) m.im _ _ _
    have hLP := h₇ B₀ L₀ Ag 𝔪 𝔟 l E m n g N k n7 hf (stagePre' E 𝔪 𝔟 ρ m g c k ω j)
      (gridTime g (k j)) hsj0 hh hJ.2.2.1
    obtain ⟨hok, hjo⟩ := h₆ 𝔪 𝔟 n6 h𝔟 h𝔟2 hmb l hl hlB _ (le_max_left _ _) hR2 _ _ _ _ _ _
      C₁ (prop12_root hroot) (fun x => prop12_field hY hO hΔ x) hO.2.2.2.2.2.2.2.2.2.1 c3 hJ
      (by positivity) hLP κ (c.cell j) (c.V j ω) (c.Φ j ω) (hG j hj) (hA j hj)
    have hEe : stageCorrE' c j ω = cellEtot (c.cell j) (c.V j ω) (c.Φ j ω) :=
      PathWarm.stageCorrE'_eq_cellEtot c j ω fun i => (hA j hj i).1.1
    rw [← hEe] at hok hjo
    have hjoin := prop_asm_data_join E 𝔪 𝔟 ρ m g hs hkm h𝔪0 hY (hPr j hO).1 hok
    change SrcJoinOK _ (stageDataE E 𝔪 𝔟 ρ m g (stageCorrE' c) k ω (k j)) 𝔟 _
    rw [hjoin]
    exact hjo

/-! ### Failure bounds and running events -/

/-- (16.2) [pa:goal] from a good source: the last step of §16.4. -/
theorem pathSubspace_of_src {d : RespData l} {p : Fin kk → Site l} {B f dim : ℝ} {q : Src l kk}
    (hp : Function.Injective p) (hB : 0 < B) (h : SrcGood d p B f dim q) :
    PathWarm.PathSubspace d.G p dim (1 / B) := by
  obtain ⟨hsupp, ⟨hPs, hPP⟩, hSP, hgram, hnorm, -, hdim⟩ := h
  set M : Matrix (Fin kk) (Fin kk) ℝ := of fun i j => q.1 (p i) j with hM
  have hsum : ∀ F : Site l → ℝ, (∀ x, (∀ i, p i ≠ x) → F x = 0) → ∑ x, F x = ∑ i, F (p i) := by
    intro F hF
    rw [← Finset.sum_image (f := F) (s := Finset.univ) (g := p) (fun a _ b _ hab => hp hab)]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => hF x fun i hi => hx ?_
    exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩
  have hSv0 : ∀ w x, (∀ i, p i ≠ x) → (q.1 *ᵥ w) x = 0 := by
    intro w x hx
    simp only [mulVec, dotProduct]
    exact Finset.sum_eq_zero fun j _ => by rw [hsupp x hx j, zero_mul]
  have hMv : ∀ w i, (M *ᵥ w) i = (q.1 *ᵥ w) (p i) := fun w i => rfl
  have hform : ∀ w, ∑ i, ∑ j, (M *ᵥ w) i * (d.G (p i) (p j)).im * (M *ᵥ w) j =
      w ⬝ᵥ (q.2 *ᵥ w) := by
    intro w
    have h1 : w ⬝ᵥ (q.2 *ᵥ w) = (q.1 *ᵥ w) ⬝ᵥ (d.G.map Complex.im *ᵥ (q.1 *ᵥ w)) := by
      rw [← hgram, srcGram, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [h1]
    simp only [dotProduct]
    rw [hsum _ fun x hx => by rw [hSv0 w x hx, zero_mul]]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mulVec, dotProduct]
    rw [hsum _ fun x hx => by
      have := hSv0 w x hx
      simp only [mulVec, dotProduct] at this
      rw [this, mul_zero], Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [map_apply, hM, of_apply]
    ring
  refine ⟨LinearMap.range M.mulVecLin, ?_, ?_⟩
  · refine hdim.trans ?_
    have h2 : q.2 = Mᵀ * ((of fun i j => (d.G (p i) (p j)).im) * M) := by
      ext a b
      have h3 := congrFun (congrFun hgram a) b
      rw [← h3, srcGram, Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
      rw [hsum _ fun x hx => by rw [transpose_apply, hsupp x hx, zero_mul]]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      rw [hsum _ fun x hx => by rw [hsupp x hx, mul_zero]]
      rfl
    have h4 : q.2.rank ≤ M.rank := by
      rw [h2]
      exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_right _ _)
    have h5 : (q.2.rank : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast h4
    rwa [← Matrix.finrank_range_mulVecLin M] at h5
  · rintro v ⟨w, rfl⟩
    simp only [mulVecLin_apply]
    rw [hform w]
    have h5 : ∑ i, (M *ᵥ w) i ^ 2 = ∑ x, (q.1 *ᵥ (q.2 *ᵥ w)) x ^ 2 := by
      rw [mulVec_mulVec, hSP, hsum _ fun x hx => by rw [hSv0 w x hx]; norm_num]
      rfl
    have h6 : w ⬝ᵥ (q.2 *ᵥ w) = ∑ j, (q.2 *ᵥ w) j ^ 2 := by
      calc w ⬝ᵥ (q.2 *ᵥ w) = w ⬝ᵥ (q.2 *ᵥ (q.2 *ᵥ w)) := by rw [mulVec_mulVec, hPP]
        _ = (q.2 *ᵥ w) ⬝ᵥ (q.2 *ᵥ w) := by
            rw [dotProduct_mulVec, ← mulVec_transpose, hPs.eq]
        _ = _ := by simp only [dotProduct, sq]
    rw [h5, h6]
    calc 1 / B * ∑ x, (q.1 *ᵥ (q.2 *ᵥ w)) x ^ 2 ≤ 1 / B * (B * ∑ j, (q.2 *ᵥ w) j ^ 2) := by
          gcongr
          exact hnorm _
      _ = _ := by field_simp

/-- Failure bounds add over a union. -/
theorem jfb_union {Ω : Type*} {Fi : MeasurableSpace Ω} [MeasurableSpace Ω] {P : Measure Ω}
    {Bad B₁ B₂ : Set Ω} {r₁ r₂ r : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr : r₁ + r₂ ≤ r)
    (hB : Bad ⊆ B₁ ∪ B₂) (h₁ : Return.JointFailureBound P Fi B₁ r₁)
    (h₂ : Return.JointFailureBound P Fi B₂ r₂) : Return.JointFailureBound P Fi Bad r := by
  intro E hE
  calc P (E ∩ Bad) ≤ P (E ∩ B₁ ∪ E ∩ B₂) :=
        measure_mono (by
          rw [← Set.inter_union_distrib_left]; exact Set.inter_subset_inter_right _ hB)
    _ ≤ P (E ∩ B₁) + P (E ∩ B₂) := measure_union_le _ _
    _ ≤ ENNReal.ofReal r₁ * P E + ENNReal.ofReal r₂ * P E := add_le_add (h₁ E hE) (h₂ E hE)
    _ = ENNReal.ofReal (r₁ + r₂) * P E := by rw [ENNReal.ofReal_add hr₁ hr₂, add_mul]
    _ ≤ _ := by gcongr

/-- A list chosen from the past, Proposition 12 [pa:prop]: if the failure bound holds at the rate
`r` for every fixed value `D` of a countable type, it holds for a value `𝒟(ω)` that is measurable
in the past. -/
theorem jfb_random {Ω ι : Type*} {Fi : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [Countable ι]
    {P : Measure Ω} (hFi : Fi ≤ mΩ) (𝒟 : Ω → ι)
    (h𝒟 : ∀ D, MeasurableSet[Fi] (𝒟 ⁻¹' {D})) (Bad : ι → Set Ω) (r : ℝ)
    (h : ∀ D, Return.JointFailureBound P Fi (Bad D) r) :
    Return.JointFailureBound P Fi {ω | ω ∈ Bad (𝒟 ω)} r := by
  intro E hE
  have hU : E ∩ {ω | ω ∈ Bad (𝒟 ω)} = ⋃ D, (E ∩ 𝒟 ⁻¹' {D}) ∩ Bad D := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage,
      Set.mem_singleton_iff]
    exact ⟨fun h => ⟨𝒟 ω, ⟨h.1, rfl⟩, h.2⟩, fun ⟨D, ⟨h1, h2⟩, h3⟩ => ⟨h1, h2 ▸ h3⟩⟩
  have hE' : ⋃ D, E ∩ 𝒟 ⁻¹' {D} = E := by
    ext ω; simp
  calc P (E ∩ {ω | ω ∈ Bad (𝒟 ω)}) ≤ ∑' D, P ((E ∩ 𝒟 ⁻¹' {D}) ∩ Bad D) := by
        rw [hU]; exact measure_iUnion_le _
    _ ≤ ∑' D, ENNReal.ofReal r * P (E ∩ 𝒟 ⁻¹' {D}) :=
        tsum_le_tsum fun D => h D _ (hE.inter (h𝒟 D))
    _ = ENNReal.ofReal r * P (⋃ D, E ∩ 𝒟 ⁻¹' {D}) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion]
        · intro D D' hDD
          refine Set.disjoint_left.2 fun ω h1 h2 => hDD ?_
          exact (h1.2 : 𝒟 ω = D).symm.trans h2.2
        · exact fun D => hFi _ (hE.inter (h𝒟 D))
    _ = _ := by rw [hE']

/-- The running intersection of two families of tests. -/
theorem stageReached_inter {Ω : Type*} (A B : Set Ω) (P Q : ℕ → Set Ω) (j : ℕ) :
    stageReached (A ∩ B) (fun i => P i ∩ Q i) j = stageReached A P j ∩ stageReached B Q j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [stageReached, ih]
    ext ω
    simp only [Set.mem_inter_iff]
    tauto

/-- The running intersection is measurable at the joins `j ≤ N` for tests measurable below `N`. -/
theorem stageReached_meas_le {Ω : Type*} {ℱ : ℕ → MeasurableSpace Ω} (hℱ : Monotone ℱ)
    {A : Set Ω} {P : ℕ → Set Ω} {N : ℕ} (hA : MeasurableSet[ℱ 0] A)
    (hP : ∀ j < N, MeasurableSet[ℱ (j + 1)] (P j)) :
    ∀ j ≤ N, MeasurableSet[ℱ j] (stageReached A P j) := by
  intro j
  induction j with
  | zero => exact fun _ => hA
  | succ j ih =>
    intro hj
    exact ((hℱ (Nat.le_succ j)) _ (ih (by omega))).inter (hP j (by omega))

/-! ### The proposition -/

/-- Proposition 12 [pa:prop], for every energy exponent and all positive gap constants. -/
theorem prop_pa (aE cg Cg : ℝ) (haE : 0 < aE) (hcg : 0 < cg) (hCg : 0 < Cg) :
    PropPa aE cg Cg := by
  have hF := first_proposal aE cg Cg haE hcg hCg free_source
  obtain ⟨L₀r, hL₀r1, hR⟩ := source_run source_pair stage_estimate 0.49 (by norm_num)
  obtain ⟨Ca, Bc, Bs, CP, hCa, hBc, hBs, hCP, h8⟩ := prop_stage aE cg Cg haE hcg hCg
  obtain ⟨CS, hCS, hF⟩ := hF
  have hCS0 : 0 < CS := by linarith
  refine ⟨Ca, Bc, Bs, CP, 4 * CS, 1 / (4 * CS), hCa, hBc, hBs, hCP, by positivity, by positivity,
    ?_⟩
  intro h₀ aμ Ab hh₀ haμ hAb
  obtain ⟨Cm, Cv, h8⟩ := h8 Ab hAb
  refine ⟨Cm, Cv, ?_⟩
  intro Mo B₀ DS aρ CF Cc h5
  obtain ⟨aS, aEnd, bS, L₀s, haS, haSE, hbS, hbS1, hL₀s, h8⟩ := h8 Mo B₀ DS aρ CF Cc h5
  obtain ⟨hB₀, hDS, haρ, hCF, hCc⟩ := h5
  refine ⟨aS, aEnd, bS, max (max 1 L₀s) L₀r, haS, haSE, hbS, hbS1,
    (le_max_left _ _).trans (le_max_left _ _), ?_⟩
  intro L₀ hL₀
  have hL₀1 : 1 ≤ L₀ := ((le_max_left _ _).trans (le_max_left _ _)).trans hL₀
  obtain ⟨Cs, jmax, C, ϑ, Ag₁, hCs, hC, hϑ, h8⟩ := h8 L₀
    (((le_max_right _ _).trans (le_max_left _ _)).trans hL₀)
  refine ⟨Cs, jmax, C, ϑ, hCs, hC, hϑ, ?_⟩
  intro δ hδ
  obtain ⟨𝔪₁, h8⟩ := h8 1 rfl
  obtain ⟨C₁, CY, 𝔪₂, hC₁, hCY, hI⟩ := central_inputs aE cg Cg Ab Bs CP B₀ aρ CF Cc aEnd bS L₀ C
    ϑ aμ haE hcg hCg hAb hBs hCP hB₀ haρ hCc (haS.trans haSE) hbS hbS1 hL₀1 hC hϑ haμ
  have hab : 0 < abExp aμ := lt_min (by norm_num [dExp]) (by linarith)
  obtain ⟨fs, Ag₃, 𝔪₃, hfs, hfsδ, hR⟩ := hR C₁ CY Ab B₀ aρ (abExp aμ) CS L₀ (δ / 2) hC₁ hCY
    hAb hB₀ haρ hab hCS ((le_max_right _ _).trans hL₀) (by linarith)
  obtain ⟨Ag₄, 𝔪₄, hF⟩ := hF h₀ aμ Ab B₀ aρ Ca Cs Bc L₀ jmax hh₀ haμ hAb hB₀ haρ hCa hCs hBc hL₀1
    (δ / 2) (min fs δ) (1 / 1000) (by linarith) (lt_min hfs hδ) (by norm_num)
  obtain ⟨𝔪₅, hT⟩ := potTest_fail B₀ DS
  obtain ⟨𝔪₆, hsmall⟩ : ∃ 𝔪₆ : ℝ, ∀ 𝔪 : ℝ, 𝔪₆ ≤ 𝔪 → 𝔪 ^ (-DS) ≤ 1 / 1000 := by
    have := (tendsto_rpow_neg_atTop hDS).eventually_le_const (by norm_num : (0 : ℝ) < 1 / 1000)
    exact Filter.eventually_atTop.1 this
  refine ⟨max Ag₁ (max Ag₃ Ag₄), max 2 (max 𝔪₁ (max 𝔪₂ (max 𝔪₃ (max 𝔪₄ (max 𝔪₅ 𝔪₆))))), ?_⟩
  intro 𝔪 𝔟 h𝔪 l _ E m n Ωs _ P _ g N k hf hE Fam hFam root nn h H D hD hw κ ρ s₀ Λ Good GoodPre
    Term StartO GoodSet
  simp only [max_le_iff] at h𝔪
  obtain ⟨h𝔪2, h𝔪1, h𝔪2', h𝔪3, h𝔪4, h𝔪5, h𝔪6⟩ := h𝔪
  have hmesh := centralFrame_meshMono aE cg Cg
  have hf1 : StageFrame aE cg Cg Ab B₀ L₀ Ag₁ 𝔪 𝔟 l E m g N k :=
    hmesh _ _ _ _ _ _ _ _ _ _ _ _ _ _ (le_max_left _ _) hf
  have hf3 : StageFrame aE cg Cg Ab B₀ L₀ Ag₃ 𝔪 𝔟 l E m g N k :=
    hmesh _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((le_max_left _ _).trans (le_max_right _ _)) hf
  have hf4 : StageFrame aE cg Cg Ab B₀ L₀ Ag₄ 𝔪 𝔟 l E m g N k :=
    hmesh _ _ _ _ _ _ _ _ _ _ _ _ _ _ ((le_max_right _ _).trans (le_max_right _ _)) hf
  obtain ⟨T, hTc, h8⟩ := h8 𝔪 𝔟 h𝔪1 l E m n Ωs P g N k hf1 Fam hFam κ
  obtain ⟨StartS, q, hSm, hqm, hSf, hSg⟩ :=
    hF 𝔪 𝔟 h𝔪4 l E m n Ωs P g N k hf4 hE root nn h H D hD hw
  obtain ⟨hrun, hI⟩ := hI 𝔪 𝔟 Ag₃ h𝔪2' l E m n Ωs g N k hf3
  have hk : StrictMono k := hf.2.2.2.2.2.2.2.2.2.2.1
  have hl32 : 𝔪 ^ 32 ≤ (l : ℝ) := hf.2.2.2.2.1
  have h𝔟 : 0 < 𝔟 := hf.1
  have hkk : 1 ≤ D.length := by
    have h1 := hD.length_ge
    have h𝔟1 : 1 ≤ 𝔟 := by
      by_contra hlt
      have := Real.rpow_le_one h𝔟.le (not_le.1 hlt).le (by linarith : (0 : ℝ) ≤ Ab)
      linarith [hf.2.2.1]
    have h2 : (1 : ℝ) ≤ H := (Real.one_le_rpow h𝔟1 hh₀.le).trans hw.2.1
    have h3 : 1 ≤ H := by exact_mod_cast h2
    have h4 : 1 ≤ nn * H := Nat.mul_pos hw.1 h3
    omega
  have hinj : Function.Injective (listSite l D) :=
    listSite_inj h𝔪2 hh₀.le haμ.le hAb h𝔟 hf.2.2.1 hl32 hD hw
  obtain ⟨TS, Q, hTSc, hQc, hR⟩ :=
    hR 𝔪 𝔟 h𝔪3 l E m n Ωs P g N k hrun κ D.length (listSite l D) q hkk hqm
  have hY : 0 < m.im := lt_of_lt_of_le (by positivity) hrun.2.2.2.2.2.2.2.1
  have hpot : ∀ j, MeasurableSet[gridPast (k (j + 1))] (potTest (l := l) (Ωs := Ωs) 𝔪 g k j) ∧
      Return.JointFailureBound (gridMeasure P) (gridPast (k j))
        (potTest (l := l) (Ωs := Ωs) 𝔪 g k j)ᶜ (𝔪 ^ (-DS)) :=
    hT 𝔪 h𝔪5 l n Ωs P g k hf.2.2.2.2.2.1 hk
  have h𝔪DS : 0 ≤ 𝔪 ^ (-DS) := Real.rpow_nonneg (by linarith) _
  have h𝔪DS1 := hsmall 𝔪 h𝔪6
  refine ⟨StartS, T, fun c j => potTest 𝔪 g k j ∩ TS c j, Q, hSm, hTc, ?_, hQc, hSf, ?_⟩
  · intro c c' j ω hcc
    have := hTSc c c' j ω hcc
    simp only [Set.mem_inter_iff, this]
  intro c hΦ hV hall hcell Start Pass
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h9⟩ := h8 c hΦ hV hall hcell
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : ℕ → Set (GridSpace (Site l) n Ωs),
    P₀ = fun j => GoodSet c j ∩ T c j := ⟨_, rfl⟩
  have h1' : 1 - 2 * 𝔪 ^ (-DS) ≤ (gridMeasure P).real (stageReached StartO P₀ 0) := by
    rw [hP₀]; exact h1
  have h3' : ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached StartO P₀ j) := by
    rw [hP₀]; exact h3
  have h6' : ∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
      (stageReached StartO P₀ j ∩ stageRej StartO P₀ j) (𝔪 ^ (-DS)) := by
    rw [hP₀]; exact h6
  have h7' : ∀ j ≤ N, ∀ ω ∈ stageReached StartO P₀ j,
      (∀ i, k 0 ≤ i → i ≤ k j → Good (stageData' E 𝔪 𝔟 ρ m g c k ω i) (gridTime g i)) ∧
      ∀ j' ≤ j, GoodPre (stagePre' E 𝔪 𝔟 ρ m g c k ω j') (gridTime g (k j')) := by
    rw [hP₀]; exact h7
  have h9' : ∀ ω ∈ stageReached StartO P₀ N, Term (stageData' E 𝔪 𝔟 ρ m g c k ω (k N)) := by
    rw [hP₀]; exact fun ω hω => (h9 ω hω).1
  clear h1 h2 h3 h4 h5 h6 h7 h9
  have hmono : Monotone fun j => gridPast (ι := Site l) (n := n) (Ωs := Ωs) (k j) :=
    fun a b hab => gridPast_mono (hk.monotone hab)
  -- the base run: the ordinary tests and the potential test
  obtain ⟨P₁, hP₁⟩ : ∃ P₁ : ℕ → Set (GridSpace (Site l) n Ωs),
    P₁ = fun j => P₀ j ∩ potTest 𝔪 g k j := ⟨_, rfl⟩
  have hr1 : ∀ j, stageReached Start P₁ j =
      stageReached StartO P₀ j ∩ stageReached StartS (potTest 𝔪 g k) j := by
    intro j; rw [hP₁]; exact stageReached_inter _ _ _ _ j
  have hmeas1 : ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start P₁ j) := by
    intro j hj
    rw [hr1]
    exact (h3' j hj).inter (stageReached_meas_le (ℱ := fun j => gridPast (k j)) hmono hSm
      (fun i _ => (hpot i).1) j hj)
  have hpotmem : ∀ j, ∀ ω ∈ stageReached StartS (potTest 𝔪 g k) j, ∀ j' < j,
      ω ∈ potTest (l := l) (Ωs := Ωs) 𝔪 g k j' := by
    intro j
    induction j with
    | zero => intro ω _ j' hj'; omega
    | succ j ih =>
      intro ω hω j' hj'
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | rfl
      · exact ih ω hω.1 j' h
      · exact hω.2
  have hsub0 : ∀ j, stageReached StartO P₀ j ⊆ StartO := by
    intro j
    induction j with
    | zero => exact subset_rfl
    | succ j ih => exact Set.inter_subset_left.trans ih
  have hIω : ∀ ω ∈ StartO, _ := fun ω hω =>
    hI Fam hFam κ c ω (fun j hj => hall j ω hj) (fun j hj => hcell j ω hj) hω.2
  have hkkμ : (D.length : ℝ) ≤ 𝔪 * 𝔟 ^ (-aμ) := hw.2.2.2
  have hR' := hR c hΦ hV Start P₁ (2 * 𝔪 ^ (-DS)) ((1 - δ / 2) * D.length) (by linarith) hmeas1
    ?_ ?_ ?_ ?_
  · obtain ⟨hR1, hR2, hR3, hR4⟩ := hR'
    have hPass : (fun j => P₁ j ∩ TS c j) = Pass := by
      funext j
      rw [hP₁, hP₀]
      exact Set.inter_assoc _ _ _
    have hR3' : ∀ j < N, Return.JointFailureBound (gridMeasure P) (gridPast (k j))
        (stageRej Start Pass j) (2 * 𝔪 ^ (-DS) + 0.49) := by
      rw [← hPass]; exact hR3
    have hR4' : ∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
        SrcGood (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) (listSite l D) (4 * CS * m.im) (srcFj 𝔪 fs j)
          ((1 - δ / 2) * D.length - δ / 2 * D.length) (Q c j ω) := by
      rw [← hPass]; exact hR4
    have hreach : ∀ j, stageReached Start Pass j =
        stageReached Start P₁ j ∩ stageReached Set.univ (TS c) j := by
      intro j
      rw [← hPass, ← stageReached_inter, Set.inter_univ]
    have hmeas : ∀ j ≤ N, MeasurableSet[gridPast (k j)] (stageReached Start Pass j) := by
      intro j hj
      rw [hreach]
      exact (hmeas1 j hj).inter (stageReached_meas_le (ℱ := fun j => gridPast (k j)) hmono
        MeasurableSet.univ hR1 j hj)
    have hto0 : ∀ j, stageReached Start Pass j ⊆ stageReached StartO P₀ j := by
      intro j
      rw [hreach, hr1]
      exact Set.inter_subset_left.trans Set.inter_subset_left
    have hsrc : ∀ j ≤ N, ∀ ω ∈ stageReached Start Pass j,
        SrcGood (stageData' E 𝔪 𝔟 ρ m g c k ω (k j)) (listSite l D) (4 * CS * m.im) (srcFj 𝔪 δ j)
          ((1 - δ) * D.length) (Q c j ω) := by
      intro j hj ω hω
      obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hR4' j hj ω hω
      refine ⟨g1, g2, g3, g4, g5, g6.trans ?_, le_trans (le_of_eq (by ring)) g7⟩
      unfold srcFj
      gcongr
      linarith
    refine ⟨?_, hmeas, ?_, ?_, fun j hj ω hω => h7' j hj ω (hto0 j hω), hR2, hsrc, ?_⟩
    · -- the start probability
      have : IsProbabilityMeasure (stdGauss (Site l)) := by unfold stdGauss; infer_instance
      have : IsProbabilityMeasure (gridMeasure (ι := Site l) P) := by
        unfold gridMeasure; infer_instance
      have hu : Set.univ ∩ (StartO ∩ StartSᶜ) = StartO ∩ StartSᶜ := Set.univ_inter _
      have e1 := hSf Set.univ MeasurableSet.univ
      rw [hu, measure_univ, mul_one] at e1
      have e2 : (gridMeasure P).real (StartO ∩ StartSᶜ) ≤ 1 / 1000 :=
        ENNReal.toReal_le_of_le_ofReal (by norm_num) e1
      have e3 : (gridMeasure P).real StartO ≤ (gridMeasure P).real Start +
          (gridMeasure P).real (StartO ∩ StartSᶜ) := by
        have : StartO = Start ∪ (StartO ∩ StartSᶜ) := by
          rw [← Set.inter_union_distrib_left, Set.union_compl_self, Set.inter_univ]
        conv_lhs => rw [this]
        exact measureReal_union_le _ _
      have e4 : 1 - 2 * 𝔪 ^ (-DS) ≤ (gridMeasure P).real StartO := h1'
      linarith
    · intro j hj
      have : stageRej Start Pass j =
          stageReached Start Pass j \ stageReached Start Pass (j + 1) := by
        ext ω
        simp only [stageRej, stageReached, Set.mem_sdiff, Set.mem_inter_iff]
        tauto
      rw [this]
      exact ((gridPast_mono (hk.monotone (Nat.le_succ j))) _ (hmeas j hj.le)).diff
        (hmeas (j + 1) hj)
    · intro j hj E' hE'
      refine (hR3' j hj E' hE').trans ?_
      gcongr
      linarith
    · intro ω hω
      refine ⟨h9' ω (hto0 N hω), ?_⟩
      have := pathSubspace_of_src hinj (by positivity) (hsrc N le_rfl ω hω)
      rwa [show (1 / (4 * CS)) / m.im = 1 / (4 * CS * m.im) by rw [div_div]]
  · -- the source at the start
    intro ω hω
    have e : stagePre' E 𝔪 𝔟 ρ m g c k ω 0 = startData E 𝔪 ρ m g (k 0) ω :=
      stagePreE_zero E 𝔪 𝔟 ρ m g _ k ω
    rw [e]
    obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hSg ω hω
    exact ⟨g1, g2, g3, g4, g5, g6.trans (min_le_left _ _), g7⟩
  · -- the join conditions
    intro j hj ω hω
    rw [hr1] at hω
    refine (hIω ω (hsub0 j hω.1)).2 j hj (hpotmem j ω hω.2) fun j' hj' => ?_
    have := (h7' j hj ω hω.1).2 j' hj'
    exact ⟨this.1.1, this.2⟩
  · -- the state conditions
    intro j hj ω hω i hi
    rw [hr1] at hω
    obtain ⟨g1, g2⟩ := h7' (j + 1) hj ω hω.1
    have hkj : k j < k (j + 1) := hk (Nat.lt_succ_self j)
    have hk0 : k 0 ≤ k j := hk.monotone (Nat.zero_le j)
    have hkN : k (j + 1) ≤ k N := hk.monotone hj
    unfold stageDs
    split_ifs with hlt
    · exact ((hIω ω (hsub0 _ hω.1)).1 _ hkkμ).1 (k j + i) (by omega) (by omega)
        (g1 (k j + i) (by omega) (by omega)).1
    · exact ((hIω ω (hsub0 _ hω.1)).1 _ hkkμ).2 (j + 1) hj (g2 (j + 1) le_rfl).1.1
  · -- the failure bound of the base run
    intro j hj
    refine jfb_union h𝔪DS h𝔪DS (by linarith) ?_ (h6' j hj) (hpot j).2
    intro ω hω
    have hω1 : ω ∈ stageReached StartO P₀ j := by
      have := hω.1
      rw [hr1] at this
      exact this.1
    by_cases hp : ω ∈ potTest (l := l) (Ωs := Ωs) 𝔪 g k j
    · left
      refine ⟨hω1, hω1, fun h => hω.2 ?_⟩
      rw [hP₁]
      exact ⟨h, hp⟩
    · exact Or.inr hp

end Anderson2D.Stage
